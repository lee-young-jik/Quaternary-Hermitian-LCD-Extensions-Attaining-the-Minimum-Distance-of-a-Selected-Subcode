# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Final manuscript (PDF)](deterministic_hermitian_lcd_en.pdf) · [LaTeX source](deterministic_hermitian_lcd_en.tex) · [Lean proof](certificates/lean/Profile.lean)

## GitHub upload contents

| Material | Files |
|---|---|
| Manuscript and formalization | English PDF and TeX source, [Lean project](certificates/lean/) with the formal proofs of the extension formulas, toolchain and dependency manifest |
| Table 1 | [78 length–dimension pairs](parent_rule/directional_table_records.json), [optimality checks for 22 codes](certificates/table1_optimality.txt) |
| Table 2 | [12 quantum-code comparisons and sources](parent_rule/eaqecc_table2_comparisons.json) |
| Construction and verification | [Parent matrices, appended blocks and verification scripts](parent_rule/), supporting records and arithmetic routines in `certificates/` and `n60_search/` |
| File inventory | [SHA-256 checksums](SHA256SUMS.txt) |

## Reproduction

Run from this directory with Python 3 and NumPy. The archive verifier checks 341 stored generator pairs. The example scripts check the protected subcode selection and the five-column extension for the parent of parameters [35,5,23].

```sh
python3 parent_rule/verify_directional_archive.py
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
