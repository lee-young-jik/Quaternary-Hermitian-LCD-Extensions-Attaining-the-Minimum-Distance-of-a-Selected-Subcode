# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Final manuscript (PDF)](deterministic_hermitian_lcd_en.pdf) · [LaTeX source](deterministic_hermitian_lcd_en.tex) · [Lean proof](certificates/lean/Profile.lean)

## Code generators

[Table 1 generators](codes/table1.jsonl) contains all 78 constructions in printed order. [Five-column example](codes/example.json) uses the generator basis displayed in the paper. [Supporting generators](codes/supporting_archive.jsonl) contains the 341 archived construction records used for comparison and verification. Some constructions appear in both collections.

Each JSONL line is one JSON object. `parent` and `output` are length, dimension and minimum distance. The strings in `generator` are rows of the complete extension matrix. For a parent of length n, the first n symbols of each row give the parent generator and the rest give the appended columns. The field symbols 2 and 3 stand for ω and ω² in GF(4), with ω² = ω + 1. In the table catalog, `protected_generator` gives the rows of the selected parent subcode B, and `table1_row` is the one-based printed row index.

Rebuild the catalogs with `python3 parent_rule/export_codes.py` (Python 3 and NumPy). The exporter checks minimum distances and Hermitian Gram ranks, and checks the protected subcode and the printed parameters for each table entry.

## GitHub upload contents

| Material | Files |
|---|---|
| Manuscript and formalization | English PDF and TeX source, [Lean project](certificates/lean/) with the formal proofs of the extension formulas, toolchain and dependency manifest |
| Table 1 | [Maximum eligible distances and attaining extension matrices](parent_rule/maximum_distance_extensions.json) for all 78 inputs |
| Distance bounds | [Lower-bound generator records and upper-bound sources for each output length and dimension](parent_rule/attained_distance_bounds.json) |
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
