"""Export complete GF(4) generators and check their distances and Hermitian Gram ranks."""
import json
import re

import numpy as np

from construct import HERE, distance, mm
from verify_directional_archive import archived_blocks, verify


def matrix_rows(matrix):
    return ["".join(map(str, row)) for row in matrix]


def code_record(source, index, parent, added, expected):
    result = verify(parent, added, expected)
    generator = [p + a for p, a in zip(parent, added)]
    return dict(source=source, record=index, parent=result["parent"], output=expected,
                generator=matrix_rows(generator))


def write_file(name, records):
    path = HERE.parent / "codes" / name
    path.parent.mkdir(exist_ok=True)
    path.write_text("".join(json.dumps(row, separators=(",", ":"))+"\n" for row in records))


def main():
    parents = {}
    archive = []
    for family, i, p, a, params in archived_blocks():
        parents[family, i] = p
        archive.append(code_record(family, i, p, a, params))
    source = (HERE.parent / "deterministic_hermitian_lcd_en.tex").read_text()
    printed = [line for line in source.split(r"\label{tab:attained}", 1)[1].split(r"\bottomrule", 1)[0].splitlines() if re.match(r"^\d+ & \$\[", line)]
    benchmark = json.loads((HERE / "literature_comparison.json").read_text())
    bounds = {(r["n"], r["k"]): r for r in benchmark["cells"]}
    upper = {(r["n"], r["k"]): r["upper"] for r in json.loads((HERE / "attained_distance_bounds.json").read_text())}
    final = []
    best = {}
    for row in json.loads((HERE / "maximum_distance_extensions.json").read_text()):
        p = parents[row["source"], row["record"]]
        code = code_record(row["source"], row["record"], p, row["added"], row["output"])
        index = row["row"]
        assert index == len(final)+1
        assert code["parent"] == row["parent"]
        basis = np.asarray(row["basis_messages"], dtype=np.uint8)
        assert not mm(basis,np.asarray(row["added"], dtype=np.uint8)).any()
        protected = mm(basis,np.asarray(p, dtype=np.uint8)).tolist()
        assert distance(protected) == row["target"] == code["output"][2]
        code.update(input_record=index, protected_generator=matrix_rows(protected), table1_row=None)
        final.append(code)
        n, k, d = code["output"]
        key = n, k
        cell = bounds.get(key)
        if cell and d > cell["lower_d"] and (key not in best or d > best[key]["output"][2]):
            best[key] = code
    table = []
    for i, (key, code) in enumerate(sorted(best.items()), 1):
        lo, hi = bounds[key]["lower_d"], bounds[key]["upper_d"]
        n, k, d = code["output"]
        assert lo < d <= hi == upper[key]
        added = n - code["parent"][0]
        ref = bounds[key]
        code["comparison_index"] = i
        table.append(dict(comparison_distance=lo, paper_table=ref["paper_table"], paper_row=ref["paper_row"], upper=hi, **code))
    write_file("direct_comparisons.jsonl", table)
    interval_rows = []
    witnesses = json.loads((HERE / "published_interval_witnesses.json").read_text())["records"]
    assert len(printed) == len(witnesses)
    family_rows = [json.loads(line)["table1_row"] for line in (HERE.parent / "codes/table1_families.jsonl").read_text().splitlines()]
    for i, witness in enumerate(witnesses, 1):
        n = witness["parent_length"]
        matrix = [[int(c) for c in row] for row in witness["generator"]]
        parent = [row[:n] for row in matrix]
        added = [row[n:] for row in matrix]
        stats = verify(parent, added, witness["output"])
        N, k, d = stats["output"]
        lo, hi = witness["literature_bounds"]
        assert stats["attachment_rank"] == N-n == 3
        assert stats["parent"][2] < d == stats["protected_minimum"] and lo < d <= hi
        updated = [d] if d == hi else [d, hi]
        assert list(map(int,re.findall(r"\d+",printed[i-1]))) == [i,*stats["parent"],4,N-n,N,k,d,4,lo,hi,*updated,family_rows.count(i)]
        interval_rows.append(dict(**witness, parent=stats["parent"], added=matrix_rows(added),
                                  protected_minimum=d, updated_bounds=[d,hi]))
    write_file("table1.jsonl", interval_rows)
    write_file("all_extensions.jsonl", final)
    write_file("supporting_archive.jsonl", archive)
    example = source.split(r"\begin{example}[A five-column extension]",1)[1].split(r"\end{example}",1)[0]
    strings = re.findall(r"\\mathtt\{([0-3,\\]+)\}", example)
    digits = [[int(c) for c in word if c.isdigit()] for word in strings[:10]]
    assert [len(word) for word in digits] == [35]*5 + [5]*5
    check = verify(digits[:5], digits[5:], [40,5,27])
    assert check["protected_minimum"] == 27
    worked = dict(parent=check["parent"], output=check["output"],
                  generator=matrix_rows([p+a for p,a in zip(digits[:5],digits[5:])]))
    (HERE.parent / "codes" / "example.json").write_text(json.dumps(worked,indent=2)+"\n")
    print(len(interval_rows), "Table 1 generators,", len(final), "survey inputs and", len(archive), "archive records verified")


if __name__ == "__main__":
    main()
