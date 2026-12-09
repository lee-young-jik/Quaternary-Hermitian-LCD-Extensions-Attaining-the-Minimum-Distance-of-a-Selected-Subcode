# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Final manuscript (PDF)](deterministic_hermitian_lcd_en.pdf) · [LaTeX source](deterministic_hermitian_lcd_en.tex) · [Lean proof](certificates/lean/Profile.lean)

## Code generators

[Table 1 generators](codes/table1.jsonl) lists one representative per parameter triple for the three-column extensions improving the intervals in Araya and Harada, Table 6 in printed order. [All 78 survey constructions](codes/all_extensions.jsonl) are also available. [Five-column example](codes/example.json) uses the generator basis displayed in the paper. [Supporting generators](codes/supporting_archive.jsonl) contains the 341 archived construction records used for comparison and verification. Some constructions appear in both collections.

Each JSONL line is one JSON object. `parent` and `output` are length, dimension and minimum distance. The strings in `generator` are rows of the complete extension matrix. For a parent of length n, the first n symbols of each row give the parent generator and the rest give the appended columns. The field symbols 2 and 3 stand for ω and ω² in GF(4), with ω² = ω + 1. In the table catalog, `table1_row` gives the printed row number, `added` the three columns, and `literature_bounds` and `updated_bounds` the intervals before and after construction. The protected code consists of the parent words whose three appended coordinates vanish. The first parent is the length-24 prefix of the stored length-27 construction. [Separate comparisons with individual published codes](codes/direct_comparisons.jsonl) concern the 78-input survey.

Rebuild the catalogs with `python3 parent_rule/export_codes.py` (Python 3 and NumPy). The exporter checks minimum distances and Hermitian Gram ranks, and checks the protected subcode and the printed parameters for each table entry.

[All 417 inequivalent extensions in Table 1](codes/table1_families.jsonl) include full generator rows and the number of words at each weight, starting at weight zero. The last three symbols of each generator row are the appended coordinates. Run `python3 parent_rule/verify_table_family.py` to enumerate the words, verify the distances of the parent, protected subcode and output, check the Hermitian LCD condition, and check distinct weight distributions within each row.

## Search through length 60

[Extension generators and comparison sources](codes/length60_extensions.jsonl) give one verified generator per retained parameter pair. The last three symbols in each row form the appended block. The field `reported_in_comparison_table` selects the 8 rows compared directly with Appendix A of Abdukhalikov, Ho and Shat (2026). The comparisons appear in one manuscript table. At (30,8), the Hermitian LCD interval 15–17 becomes 16–17. The status field distinguishes cases matched by a checked reference construction from those for which we found no same-parameter entry in the direct-comparison appendix. Run `python3 parent_rule/verify_length60_extensions.py` to check the parent, protected and output distances and the Hermitian LCD condition.

[Coverage](n60_search/coverage.json) records the finite block trials by length and dimension. [Comparison bounds](n60_search/comparison.json) and [checks on published generators](n60_search/reference_checks.json) describe the reference values used for screening. In the latter file, coordinate indices start at zero in the recorded source generator. The search certifies the displayed protected subcode; maximum distance among all eligible subcodes was checked separately for the original 78 inputs.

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
