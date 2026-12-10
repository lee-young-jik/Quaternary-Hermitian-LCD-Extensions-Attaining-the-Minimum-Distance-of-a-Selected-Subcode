"""Verify the three printed tables and the maximal protected distance of each parent."""
import gzip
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


def check_parent_catalog(tables):
    root = HERE.parent
    records = [json.loads(line) for line in (root / "codes/table_parents.jsonl").read_text().splitlines()]
    parents = {(r["table"], r["row"]): r for r in records}
    assert len(records) == len(parents) == sum(map(len, tables))
    earlier = {}
    for table_no, rows in enumerate(tables, 1):
        for row in rows:
            record = parents[table_no, row[f"table{table_no}_row"]]
            for field in ("construction_id", "parent", "output"):
                assert record[field] == row[field]
            n, k, _ = row["parent"]
            matrix = [word[:n] for word in row["generator"]]
            assert record["parent_generator"] == matrix
            P = np.array([list(map(int, word)) for word in matrix], dtype=np.uint8)
            assert record["hull_dimension"] == k - rank(mm(P, star(P)))
            N, _, d = row["output"]
            assert record["append_length"] == N - n and record["maximum_eligible_distance"] == d
            lower = (row["literature_comparator"]["parameters"][2] if table_no == 1
                     else row["derived_interval"][0])
            assert record["comparison_distance"] == lower < d
            if ref := record.get("parent_source"):
                name = ref["file"]
                if name not in earlier:
                    with gzip.open(root / name, "rt") as stream:
                        earlier[name] = stream.read().splitlines()
                source = json.loads(earlier[name][ref["line"] - 1])
                assert (source["n"], source["k"]) == (n, k)
                assert source["generator"] == matrix and source["hull_dimension"] == record["hull_dimension"]
            for ref in record["matching_earlier_records"]:
                name = ref["file"]
                if name not in earlier:
                    earlier[name] = (root / name).read_text().splitlines()
                old = json.loads(earlier[name][ref["line"] - 1])
                assert old["parent"] == row["parent"]
                assert [word[:n] for word in old["generator"]] == matrix


def check_quantum_table(source, catalog, derived):
    path = HERE.parent / "codes/table3.jsonl"
    records = [json.loads(line) for line in path.read_text().splitlines()]
    table = source.split(r"\label{tab:quantum}", 1)[1].split(r"\bottomrule", 1)[0]
    printed = [line for line in table.splitlines() if line[:1].isdigit()]
    assert len(printed) == len(records) > 0
    classical = {(table_no, r[f"table{table_no}_row"]): r["output"]
                 for table_no, rows in [(1, catalog), (2, derived)] for r in rows}
    for i, (entry, line) in enumerate(zip(records, printed), 1):
        n, k, d = classical[entry["hermitian_table"], entry["hermitian_row"]]
        assert entry["table3_row"] == i and entry["obtained"] == [n, k, d, n-k]
        prev_n, prev_k, prev_d, prev_c = entry["comparison"]
        assert (prev_n, prev_k, prev_c) == (n, k, n-k)
        gain = d - prev_d
        assert gain == entry["distance_gain"] and gain > 0
        assert line == (f"{i} & $[{n},{k},{d}]^H_4$ & $[[{n},{k},{d};{n-k}]]_2$ & "
                        f"$[[{n},{k},{prev_d};{n-k}]]_2$ & $+{gain}$" + r"\\")
    return len(records)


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
            assert dim == k and N == m and comp["zero_coordinates"] == 0 and lower < d <= upper
            cell = line.split(" & ")[-1]
            expected = f"{lower}--{upper}"
            assert cell.removesuffix(r"\\") == expected
            assert (r"\dagger" in line) == record["dagger"]
        archive = [json.loads(line) for line in (HERE.parent / "codes/maximal_extensions.jsonl").read_text().splitlines()]
        indexed = {record["construction_id"]: record for record in archive}
        for row in rows:
            assert indexed[row["construction_id"]] == {k: v for k, v in row.items() if k not in ("table1_row", "literature_comparator")}
        derived = [json.loads(line) for line in (HERE.parent / "codes/table2.jsonl").read_text().splitlines()]
        derived_tex = source.split(r"\label{tab:derived}", 1)[1].split(r"\end{longtable}", 1)[0]
        derived_lines = [line for line in derived_tex.splitlines() if line[:1].isdigit()]
        assert len(derived) == len(derived_lines)
        listed = {tuple(r["output"]) for r in rows + derived}
        for i, (r, line) in enumerate(zip(derived, derived_lines), 1):
            N, k, d = r["output"]
            a = indexed[r["construction_id"]]
            assert all(a[key] == r[key] for key in ("parent", "output", "generator", "dagger", "upper_source"))
            m, dim, b = r["linear_seed"]
            assert (m, dim) == (N-k, k)
            w = r["shorter_lcd"]
            if w:
                assert w[0] < N and w[1] == k
                if ref := r.get("shorter_generator_record"):
                    path = HERE.parent / ref["file"]
                    witness = json.loads(path.read_text().splitlines()[ref["line"] - 1])
                    assert witness["output"] == w
                    W = np.array([list(map(int, s)) for s in witness["generator"]], dtype=np.uint8)
                    assert W.shape == (k, w[0]) and rank(mm(W, star(W))) == k
                    weights = np.count_nonzero(mm(digits(np.arange(4**k), k), W), axis=1)
                    assert weights[1:].min() == w[2]
                else:
                    assert tuple(w) in listed
            lower, upper = r["derived_interval"]
            assert max(b, w[2] if w else 0) == lower < d <= upper == a["linear_upper_bound"]
            assert r["updated_interval"] == [d, upper]
            assert r["table2_row"] == i and line.startswith(f"{i} & ")
            assert line.endswith(f"{lower}--{upper}" + r"\\")
            for key in ("parent", "output"):
                assert "[" + ",".join(map(str, r[key])) + "]" in line
            assert (r"\dagger" in line) == (d == upper)
        for record in archive:
            check(record, checker)
    check_parent_catalog([rows, derived])
    quantum_count = check_quantum_table(source, rows, derived)
    print(f"Verified {len(rows)} published comparisons, {len(derived)} derived intervals, "
          f"{len(archive)} maximal-subcode constructions and {quantum_count} EAQECC rows.")


if __name__ == "__main__":
    main()
