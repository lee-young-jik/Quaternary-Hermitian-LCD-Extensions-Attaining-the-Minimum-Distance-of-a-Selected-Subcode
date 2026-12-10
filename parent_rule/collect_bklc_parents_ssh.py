"""Freeze one Magma BKLC parent per pair and record its Hermitian hull."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from construct import HERE


def parse(text, length):
    records = []
    finished = False
    for line in text.splitlines():
        if match := re.fullmatch(r"(PARENT|MISSING|FAILED) (\d+) (\d+)(?: (\d+))?", line):
            status, n, k, h = match.groups()
            record = {"n": int(n), "k": int(k), "status": status.lower()}
            if status == "PARENT":
                record.update(hull_dimension=int(h), generator=[])
            records.append(record)
        elif match := re.fullmatch(r"ROW ([0-3]+)", line):
            records[-1]["generator"].append(match[1])
        elif line.strip() == f"DONE {length}":
            finished = True
    if not finished or [(r["n"], r["k"]) for r in records] != [(length, k) for k in range(4, length + 1)]:
        raise ValueError(f"incomplete Magma response for n={length}")
    for r in records:
        if r["status"] == "parent":
            g = r["generator"]
            if len(g) != r["k"] or any(len(row) != length for row in g):
                raise ValueError(f"invalid Magma generator size for n={length}, k={r['k']}")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="Local directory for per-length records")
    parser.add_argument("--host", required=True, help="Configured SSH endpoint")
    parser.add_argument("--socket", type=Path, help="Existing SSH control socket")
    parser.add_argument("--first", type=int, default=4)
    parser.add_argument("--last", type=int, default=100)
    args = parser.parse_args()
    if not 4 <= args.first <= args.last <= 100:
        parser.error("expected 4 <= first <= last <= 100")
    args.destination.mkdir(parents=True, exist_ok=True)
    ssh = ["ssh", "-T", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
           "-o", "ConnectTimeout=8", "-o", "ServerAliveInterval=10", "-o", "ServerAliveCountMax=2"]
    if args.socket:
        ssh += ["-S", str(args.socket)]
    ssh += [args.host, "exec magma -b"]
    source = (HERE / "collect_bklc_parents.m").read_text()
    for length in range(args.first, args.last + 1):
        path = args.destination / f"parents-{length:03}.jsonl"
        if path.exists():
            continue
        res = subprocess.run(ssh, input=f"parent_length := {length};\n{source}", text=True,
                             capture_output=True, timeout=180)
        if res.returncode:
            raise SystemExit(res.stderr.strip() or res.stdout.strip())
        records = parse(res.stdout, length)
        pending = path.with_suffix(".tmp")
        pending.write_text("".join(json.dumps(record) + "\n" for record in records))
        pending.replace(path)
        print(f"n={length}: {sum(r['status']=='parent' for r in records)} BKLC parents", flush=True)


if __name__ == "__main__":
    main()
