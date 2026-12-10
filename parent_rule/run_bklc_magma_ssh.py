"""Search fixed BKLC parents on Magma over SSH. Save one result per parent."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess

import numpy as np

from construct import HERE, mm, reduce_rows, star


def parse_results(text, parents):
    records = {}
    finished = False
    result = None
    for line in text.splitlines():
        if line == "DONE":
            finished = True
        elif line.startswith("RESULT "):
            _, n, k, status, *fields = line.split()
            key = (int(n), int(k))
            if key in records or key not in parents:
                raise ValueError(f"unexpected Magma result {key}")
            result = dict(n=key[0], k=key[1], status=status)
            records[key] = result
            if status == "verified_extension":
                d, target, length, option = map(int, fields)
                result.update(parent_distance=d, protected_distance=target,
                              output=[length, key[1], target], quotient_option=option, suffix=[])
            elif fields:
                (d,) = map(int, fields)
                result["parent_distance"] = d
        elif match := re.fullmatch(r"SUFFIX ([0-3]+)", line):
            result["suffix"].append(match[1])
    if not finished or records.keys() != parents.keys():
        raise ValueError("Magma did not return one complete result per parent:\n" + text[-1800:])
    for key, r in records.items():
        parent = parents[key]
        P = np.array([list(map(int, row)) for row in parent["generator"]], dtype=np.uint8)
        gamma = mm(P, star(P))
        assert r["k"] - len(reduce_rows(gamma)[1]) == parent["hull_dimension"]
        if r["status"] != "verified_extension":
            continue
        size = r["output"][0] - r["n"]
        if len(r["suffix"]) != r["k"] or any(len(row) != size for row in r["suffix"]):
            raise ValueError(f"Magma returned an invalid suffix for {key}")
        A = np.array([list(map(int, row)) for row in r["suffix"]], dtype=np.uint8)
        assert len(reduce_rows(A)[1]) == 3
        assert len(reduce_rows(gamma ^ mm(A, star(A)))[1]) == r["k"]
    return records


def run_file(path, destination, ssh, source):
    output = destination / path.name.replace("parents-", "results-")
    if output.exists():
        return output
    entries = [json.loads(line) for line in path.read_text().splitlines()]
    parents = {(r["n"], r["k"]): r for r in entries if r["status"] == "parent"}
    matrices = []
    for (n, k), r in parents.items():
        codes = ",".join("".join(r["generator"]))
        matrices.append(f"<[{n},{k}],[{codes}]>")
    parent_expression = "[" + ",".join(matrices) + "]"
    req = f"parents := {parent_expression};\n{source}"
    response = subprocess.run(ssh, input=req, text=True, check=True,
                              capture_output=True, timeout=300)
    results = parse_results(response.stdout, parents)
    rows = [results.get((r["n"], r["k"]), r) for r in entries]
    temp = output.with_suffix(".tmp")
    temp.write_text("".join(json.dumps(row) + "\n" for row in rows))
    temp.replace(output)
    print(f"{path.stem}: {sum(r['status']=='verified_extension' for r in rows)} verified", flush=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parents", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--host", required=True)
    parser.add_argument("--socket", type=Path)
    parser.add_argument("--first", type=int, default=4)
    parser.add_argument("--last", type=int, default=100)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=3)
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=True)
    if not 4 <= args.first <= args.last <= 100:
        parser.error("expected 4 <= first <= last <= 100")
    paths = [args.parents / f"parents-{length:03}.jsonl"
             for length in range(args.first, args.last + 1)]
    missing = [p.name for p in paths if not p.is_file()]
    if missing:
        parser.error("missing frozen parent files: " + ", ".join(missing))
    ssh = ["ssh", "-T", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
           "-o", "ConnectTimeout=8", "-o", "ServerAliveInterval=10", "-o", "ServerAliveCountMax=2"]
    if args.socket:
        ssh += ["-S", str(args.socket)]
    ssh += [args.host, "exec magma -b"]
    source = (HERE / "search_bklc_magma.m").read_text()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(lambda path: run_file(path, args.destination, ssh, source), paths))


if __name__ == "__main__":
    main()
