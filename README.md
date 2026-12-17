# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Theorem 3.2](Hermitian/Theorem32.lean) constructs an extension attaining the selected distance using [paired columns](Hermitian/PairedColumns.lean). [Corollary 3.3](Hermitian/Corollary33.lean) uses [two explicit self-orthogonal blocks](Hermitian/QuaternaryBlocks.lean) to attain the same distance with $h+3\max\{2,\lceil t/2\rceil\}$ columns, where $t$ is the required distance gain and $h$ is the hull dimension. [Corollary 3.7](Hermitian/RankCriterion.lean) proves the prescribed-rank criterion for a positive distance gain without a length constraint. The protected subcode is represented in message coordinates.

[Proofs by theorem](Hermitian/) · [Proof index](ProofIndex.lean) · [Axiom report](axioms.txt) · [Finite checks](Checks/)

## General proofs

With elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean ProofIndex.lean
```

The 16 declarations in the index depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks

Run `lake build TableChecks` separately. The finite checks use `native_decide` and rely on the Lean compiler. Published bounds and database provenance are external inputs.
