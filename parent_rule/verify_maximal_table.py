"""Verify Table 1, including optimal selection of B within each listed parent."""
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from attain_maximum import digits
from construct import HERE, mm, rank, star


def check(record, checker):
    n, k, d_parent = record["parent"]
    N, dimension, target = record["output"]
    G = np.array([list(map(int, s)) for s in record["generator"]], dtype=np.uint8)
    assert k == dimension and G.shape == (k, N) and np.all(G < 4)
    P, A = G[:, :n], G[:, n:]
    assert rank(P) == k and rank(A) == 3 and rank(mm(G, star(G))) == k
    messages = digits(np.arange(4**k), k)
    weights = np.count_nonzero(mm(messages, P), axis=1)
    gains = np.count_nonzero(mm(messages, A), axis=1)
    protected = (gains == 0)
    protected[0] = False
    assert protected.sum() == 4**(k - 3) - 1
    assert int(weights[1:].min()) == d_parent < target
    assert int(weights[protected].min()) == int((weights + gains)[1:].min()) == target
    hull = ~mm(messages, mm(P, star(P))).any(axis=1)
    assert not (hull & protected).any()
    weights[hull] = 0
    data = f"{k} {target}\n" + " ".join(map(str, weights))
    subprocess.run([checker], input=data, text=True, check=True)
    upper = record["linear_upper_bound"]
    assert target <= upper and record["dagger"] == (target == upper)


def main():
    rows = [json.loads(line) for line in (HERE.parent / "codes/table1.jsonl").read_text().splitlines()]
    source = (HERE.parent / "deterministic_hermitian_lcd_en.tex").read_text()
    table = source.split(r"\label{tab:attained}", 1)[1].split(r"\bottomrule", 1)[0]
    printed = [line for line in table.splitlines() if line[:1].isdigit()]
    assert len(rows) == len(printed)
    with tempfile.TemporaryDirectory() as directory:
        checker = Path(directory) / "check_maximum"
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "check_subcode_maximum.cpp"),
                        "-o", str(checker)], check=True)
        for i, (record, line) in enumerate(zip(rows, printed), 1):
            assert record["table1_row"] == i and line.startswith(f"{i} & ")
            for key in ["parent", "output"]:
                assert "[" + ",".join(map(str, record[key])) + "]" in line
            comp = record["literature_comparator"]
            N, k, d = record["output"]
            m, dim, lower = comp["parameters"]
            upper = record["linear_upper_bound"]
            assert dim == k and N - m == comp["zero_coordinates"] >= 0 and lower < d <= upper
            cell = line.split(" & ")[-1]
            assert cell.startswith(f"${lower}" + r"\text{--}" + str(upper))
            assert comp["reference"] in cell and f"Table~{comp['table']}" in cell
            assert (r"\dagger" in line) == record["dagger"]
        archive = [json.loads(line) for line in (HERE.parent / "codes/maximal_extensions.jsonl").read_text().splitlines()]
        indexed = {record["construction_id"]: record for record in archive}
        for row in rows:
            assert indexed[row["construction_id"]] == {k: v for k, v in row.items() if k not in ("table1_row", "literature_comparator")}
        for record in archive:
            check(record, checker)
    print(f"Verified {len(rows)} cited intervals and {len(archive)} maximal-subcode constructions.")


if __name__ == "__main__":
    main()
