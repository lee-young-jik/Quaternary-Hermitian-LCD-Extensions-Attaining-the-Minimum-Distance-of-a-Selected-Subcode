# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Final manuscript (PDF)](deterministic_hermitian_lcd_en.pdf) · [LaTeX source](deterministic_hermitian_lcd_en.tex) · [Lean proof](certificates/lean/Profile.lean)

## Results in the manuscript

Example 3.1 extends the BKLC [12,4,7] parent to a Hermitian LCD [18,4,11] code. The four rows in `example31Rows` reproduce the printed matrix. In [TableChecks.lean](certificates/lean/TableChecks.lean), `example31_parameters` checks the code and `example31_five_columns_insufficient` exhausts the five-column choices for its selected subcode.

[Table 1](codes/table1.jsonl) contains one generator per printed row, in order. The parent occupies the first `parent[0]` coordinates. The remaining columns form the appended rank-three block. Symbols 2 and 3 denote ω and ω². Rows are ordered by parent length. Rows 1, 3 and 4 compare both endpoints directly with Araya and Harada, Table 6. Row 8 compares with Table 5 of Lu et al. The thirteen individual-code comparisons use quaternary linear upper bounds. [The construction archive](codes/maximal_extensions.jsonl) contains the full generator matrices.

[Table 2](codes/table2.jsonl) records the linear seed at length N−k, the upper-bound source, any shorter LCD code used to strengthen the lower bound, and the verified extension generator for each derived interval.

[Table 3](codes/table3.jsonl) links each of the ten EAQECCs to its Hermitian LCD generator in Table 1 or Table 2. Each row gives the obtained and comparison parameters in the order (length, logical dimension, distance, shared entangled pairs), the source of the explicitly listed comparison code and the distance gain.

[Parent generators by table row](codes/table_parents.jsonl) gives the exact input matrix,
its Hermitian hull dimension, the maximum eligible protected distance, the number of
appended columns and the comparison distance for each printed construction. The
optional earlier-record links identify archived records with the same parent matrix.
They document where that matrix also occurs in the archive. A row without a matching
earlier record can be reproduced using the parent matrix included in the catalog.

Run `python3 parent_rule/verify_maximal_table.py` with Python 3, NumPy and a C++17 compiler. The verifier enumerates all messages to check the parent, protected and extended minimum distances and the Hermitian Gram rank. It then checks that no codimension-three subspace disjoint from the parent hull has larger minimum distance. The archive contains 70 constructions. Tables 1 and 2 use 64 of them. The verifier checks the printed parameters, intervals and dagger marks in Tables 1 and 2. It also matches each Table 3 row to its generator and checks both quantum parameter sets and the reported distance gain.

## BKLC constructions in the result tables

[Comparison records](codes/bklc_table_comparisons.jsonl) link the incorporated
BKLC extensions to the fixed parents, the published comparison or the derived
interval, and the linear bound sources. Table 1 records the distance-42 code at
(63,6), compared with distance 40 in Abdukhalikov et al., Appendix A, Table A7.
Table 2 incorporates the verified intervals from the derived comparison pass.
The code of length 63 and distance 42 also gives a code of length 64 by zero
padding, which covers the earlier length-64, distance-41 entry.

## Open comparison targets

[Araya–Harada Table 6 search log](parent_rule/araya_harada_open_targets.csv)
lists all 143 length–dimension pairs whose published lower and upper endpoints
differ. Each pair was screened for rank-three extensions of three to six added
columns. The four archived sweep reports in `parent_rule/` record the numbers
of parents, quotient spaces and column blocks tested at each target. The search
sampled parents and quotient spaces and used a bounded block selection for four
to six columns. The three verified gains in the catalog are the constructions
already listed in manuscript Table 1. The sweep records no further verified gain.

## Repository contents

| Material | Files |
|---|---|
| Manuscript and formalization | English PDF and TeX source, [Lean project](certificates/lean/) with the formal proofs of the extension formulas, toolchain and dependency manifest |
| Full survey | [Maximum eligible distances and attaining extension matrices](parent_rule/maximum_distance_extensions.json) for all 78 inputs |
| Published intervals | [Araya–Harada Table 6 entries and generating matrices](parent_rule/published_interval_witnesses.json) |
| Distance bounds | [Direct literature comparisons at matching lengths and dimensions](parent_rule/literature_comparison.json), [verified generator bounds and Grassl upper bounds](parent_rule/attained_distance_bounds.json) |
| Construction and verification | [Parent matrices, appended blocks and verification scripts](parent_rule/), supporting records and arithmetic routines in `certificates/` and `n60_search/` |
| File inventory | [SHA-256 checksums](SHA256SUMS.txt) |

## Reproduction

Run from this directory with Python 3 and NumPy. The archive verifier checks 341 stored generator pairs. The archived example scripts check the protected subcode selection and the five-column extension for the parent of parameters [35,5,23].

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
lake build
lake env lean TableChecks.lean
```

The default build checks the general proofs. The minimum distance used in the paper equals the infimum of the Mathlib Hamming distances between distinct codewords. `PackedWeight.lean` proves that the byte counter used for the table certificates computes the Hamming norm of the decoded bits (using both coefficient planes for a quaternary word).

The general proofs construct the suffix from the parent and the selected subspace, prove the unrestricted-length parent test in both directions, and derive the Gram and weight tests for column multiplicities. The finite checks use Lean’s native evaluator on the generators for the 16 rows of Table 1 and the 48 rows of Table 2. They enumerate the parent, the protected messages and the extension, check the Hermitian Gram condition, and search the echelon bases for a better eligible protected subcode. The archived five-column example also checks all maximizing subcodes and their least total deficit. The numerical comparisons use the published distances and upper bounds as inputs.

The theorem `maximizing_parent_extension` starts with the parent generator and the eligibility hypothesis. It selects a maximizing subspace and returns the length, rank, trivial hull, preservation of protected words and exact distance. In `Quantum.lean`, `lcd_to_eaqecc` derives the binary entanglement-assisted stabilizer parameters from the Hermitian LCD condition using the binary trace form.

The table certificates assert that the packed quaternary generator checks return their specified values. The structural theorems use matrices over a field with Hermitian conjugation. Published comparison values and literature coverage are external inputs.

## Search at a fixed output length

Choose a target length (N), a dimension (k), and a documented comparison distance (L)
before selecting a parent. For a supplied parent of length (n), the search has exactly
(N-n) new coordinates available. It tests eligible protected subcodes in descending
order of their minimum distance (d(B)), restricting to (d(B)>max{L,d(C)}).
A minimum-weight parent word can gain at most (N-n), which gives an early rejection
test. For the remaining subcodes, the search tests multisets of the 21 projective
column directions against the directional deficits and the Hermitian Gram condition.
A shorter successful extension can be padded with zero columns to reach (N).

```sh
python3 parent_rule/search_fixed_length.py --table1-row 1 --length 27 --lower 15
```

This reproduces a `[27,6,16]` Hermitian LCD code from the `[23,6,12]` parent. Use
`--parent MATRIX.json` in place of `--table1-row 1` for a supplied generator matrix.
The current implementation enumerates subspaces for dimensions 4 through 6.
Its result applies to the supplied parent and rank-three extensions preserving
a subcode and attaining its minimum distance. The supplied comparison distance
is an input, and the search verifies the returned generator independently.

### Parent coverage through length 100

The [full-grid search log](parent_rule/full_parent_grid_through_100.jsonl.gz)
records one supplied parent per pair across all 4,753 pairs
\(4\le k\le n\le100\). At dimensions 4 through 6 we use the projective
sweep with exact subcode maximization. At dimensions 7 through 100 we use
systematic parents with a parity block given by quartic residue classes
modulo 101. This pass tests messages of support at most two and up to four
rank-three quotient maps. It retains a positive witness only when the
extension is Hermitian LCD and the protected minimum is proved and attained.
It advances to the next pair after each attempt. An unresolved entry may
require a larger support search or additional quotient maps.

```sh
python3 parent_rule/run_full_parent_grid.py /tmp/r2-full-parent-grid.jsonl.gz
```

The [systematic projective sweep](parent_rule/projective_parent_sweep_4_6.jsonl)
tested one parent per pair (4\le k\le6, k\le n\le100) with the same rule in all
three dimensions. Each sequence begins with the standard basis and prioritizes
columns that increase the weights of the lightest current words. Ties are
resolved in the recorded projective order. The log includes the parent matrix,
the eligibility outcome, and the verified appended block when one was obtained.

```sh
python3 parent_rule/run_projective_parent_sweep.py /tmp/r2-projective-sweep.jsonl --dimension 4 --dimension 5 --dimension 6
```

The two dimension-four sweeps tested one parent at every length from 4 to 100 in
each run. Each sweep used successive prefixes of a sequence of projective columns.
A greedy score favored columns that increased the weights of light words, and a
fixed seed resolved ties (121031 and 121102, respectively). The
[first sweep](parent_rule/ordered-parent-lengths-4-100.json) and
[second sweep](parent_rule/ordered-parent-lengths-second-4-100.json) record the outcome
at each length, including cases where the bounded column search produced no witness.
The printed tables retain parents with lengths between 23 and 94 and dimensions
between 4 and 9.


```sh
python3 parent_rule/audit_parent_grid.py /tmp/r2-parent-grid.jsonl
```

The grid includes every (1\le k\le n\le100), ordered by parent length and dimension.
It links the generator records available in the released catalogs and computes
their Hermitian hull dimensions. A candidate that passes the hull test still
needs a suitable protected subcode and a verified extension. An empty candidate
list records missing input material in these catalogs.

The [parent campaign results](parent_rule/parent_campaign_through_100.jsonl)
record the construction run on the archived matrices of dimensions 4 through 6.
Every successful record stores a maximizing protected basis and the appended
block. The run verifies the output against its parent and supplies the
generator needed for a separate comparison at the output length.

```sh
python3 parent_rule/run_parent_campaign.py /tmp/r2-parent-campaign.jsonl
```

### One BKLC parent per length and dimension

Magma 2.28-20 was run over SSH. The
[frozen input bank](parent_rule/bklc_magma_2_28_20_parents.jsonl.gz) records one
GF(4) BKLC representative for each available pair of parent length and dimension
through 100. There are 4,752 parents for 4,753 pairs; Magma returned no BKLC
generator for (100, 67). The hull and candidate search results are in the
[Magma log](parent_rule/bklc_magma_2_28_20_results.jsonl.gz). For a fixed parent,
the pass tests at most eight quotient maps. Minimum weights are exact when
returned. For higher-dimensional codes in this pass, we certify the minimum
using a systematic basis and messages of support at most two when those suffice.
The [exact small-dimension pass](parent_rule/bklc_magma_2_28_20_small_exact.jsonl)
independently maximizes the protected distance for the frozen parents at dimensions
4 through 6.

To reproduce on a server with Magma, run the collector and search with the same
host and authenticated SSH control socket:

```sh
python3 parent_rule/collect_bklc_parents_ssh.py bklc-parents --host "$MAGMA_HOST" --socket "$MAGMA_SOCKET"
python3 parent_rule/run_bklc_magma_ssh.py bklc-parents bklc-results --host "$MAGMA_HOST" --socket "$MAGMA_SOCKET"
python3 parent_rule/verify_bklc_small_dimensions.py bklc-parents bklc-small-exact.jsonl
```

## Earlier searches

[78 survey constructions](codes/all_extensions.jsonl), [archived five-column example](codes/example.json), [341 supporting records](codes/supporting_archive.jsonl), and [the earlier three-column families](codes/table1_families.jsonl) retain their original numbering. Use `python3 parent_rule/export_codes.py` to rebuild the survey and archive catalogs and `python3 parent_rule/verify_table_family.py` to check the earlier families. [Generators through length 60](codes/length60_extensions.jsonl) and [reference checks](n60_search/reference_checks.json) give the earlier fixed-subcode comparison data.

## Search beyond length 60

[Three-column extensions](codes/length-over-60-extensions.jsonl) give the best verified generator found for each of 106 output length–dimension pairs beyond length 60. Their last three columns form the appended blocks. The search baseline in that file is internal to the campaign. The [additional length-60 results](codes/additional-rank-three-extensions.json) also record the reference check for each trial.

[Two optimal dimension-four families](codes/simplex-optimal-families.json) retain the original appended blocks and add \(t\) projective simplex blocks to the parents. Every nonzero message gains \(64t\) in weight. The simplex Gram matrix vanishes and the appended block retains its kernel, so the protected and output distances increase together. The Griesmer sum increases by \(85t\) at dimension four, preserving the optimality certificates. The file gives explicit examples for \(t=1,2\). For the simplex block and its Gram identity see [Optimal Quaternary Hermitian LCD Codes](https://doi.org/10.3390/e26050373).
