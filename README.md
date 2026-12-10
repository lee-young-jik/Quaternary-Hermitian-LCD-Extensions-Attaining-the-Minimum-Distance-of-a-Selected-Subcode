# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Final manuscript (PDF)](deterministic_hermitian_lcd_en.pdf) · [LaTeX source](deterministic_hermitian_lcd_en.tex) · [Lean proof](certificates/lean/Profile.lean)

## Table 1

[The catalog](codes/table1.jsonl) contains one generator per printed row, in order. The parent occupies the first `parent[0]` coordinates. The remaining columns form the appended rank-three block. Symbols 2 and 3 denote ω and ω². Each row gives the cited Hermitian LCD comparator, its original length and any appended zeros. Four comparators have matching output parameters. The upper endpoint is a quaternary linear upper bound except for the published Hermitian LCD interval in row 1. [All 23 constructions](codes/maximal_extensions.jsonl) include the full generators and the independent optimality checks.

Run `python3 parent_rule/verify_maximal_table.py` with Python 3, NumPy and a C++17 compiler. The verifier enumerates all messages to check the parent, protected and extended minimum distances and the Hermitian Gram rank. It then checks that no codimension-three subspace disjoint from the parent hull has larger minimum distance. All printed parameters, intervals and dagger marks are compared with the catalog.

## Earlier searches

[78 survey constructions](codes/all_extensions.jsonl), [five-column example](codes/example.json), [341 supporting records](codes/supporting_archive.jsonl), and [the earlier three-column families](codes/table1_families.jsonl) retain their original numbering. Use `python3 parent_rule/export_codes.py` to rebuild the survey and archive catalogs and `python3 parent_rule/verify_table_family.py` to check the earlier families. [Generators through length 60](codes/length60_extensions.jsonl) and [reference checks](n60_search/reference_checks.json) give the earlier fixed-subcode comparison data.

## Search beyond length 60

[Three-column extensions](codes/length-over-60-extensions.jsonl) give the best verified generator found for each of 106 output length–dimension pairs beyond length 60. Their last three columns form the appended blocks. The search baseline in that file is internal to the campaign. The [additional length-60 results](codes/additional-rank-three-extensions.json) also record the reference check for each trial.

[Two optimal dimension-four families](codes/simplex-optimal-families.json) retain the original appended blocks and add \(t\) projective simplex blocks to the parents. Every nonzero message gains \(64t\) in weight. The simplex Gram matrix vanishes and the appended block retains its kernel, so the protected and output distances increase together. The Griesmer sum increases by \(85t\) at dimension four, preserving the optimality certificates. The file gives explicit examples for \(t=1,2\). For the simplex block and its Gram identity see [Optimal Quaternary Hermitian LCD Codes](https://doi.org/10.3390/e26050373).

## GitHub upload contents

| Material | Files |
|---|---|
| Manuscript and formalization | English PDF and TeX source, [Lean project](certificates/lean/) with the formal proofs of the extension formulas, toolchain and dependency manifest |
| Full survey | [Maximum eligible distances and attaining extension matrices](parent_rule/maximum_distance_extensions.json) for all 78 inputs |
| Published intervals | [Araya–Harada Table 6 entries and generating matrices](parent_rule/published_interval_witnesses.json) |
| Distance bounds | [Direct literature comparisons at matching lengths and dimensions](parent_rule/literature_comparison.json), [verified generator bounds and Grassl upper bounds](parent_rule/attained_distance_bounds.json) |
| Construction and verification | [Parent matrices, appended blocks and verification scripts](parent_rule/), supporting records and arithmetic routines in `certificates/` and `n60_search/` |
| File inventory | [SHA-256 checksums](SHA256SUMS.txt) |

## Reproduction

Run from this directory with Python 3 and NumPy. The archive verifier checks 341 stored generator pairs. The example scripts check the protected subcode selection and the five-column extension for the parent of parameters [35,5,23].

```sh
python3 parent_rule/verify_directional_archive.py
python3 parent_rule/attain_maximum.py
python3 parent_rule/verify_protected_example.py
python3 parent_rule/search_directional_extension.py
latexmk -xelatex deterministic_hermitian_lcd_en.tex
```

To check the Lean formalization, run:

```sh
cd certificates/lean
lake exe cache get
lake env lean Profile.lean
```
