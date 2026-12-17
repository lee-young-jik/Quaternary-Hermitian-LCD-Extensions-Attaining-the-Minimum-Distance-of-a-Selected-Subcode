# Quaternary Hermitian LCD Extensions Attaining the Minimum Distance of a Selected Subcode

[Theorem 3.1](Hermitian/RankCriterion.lean) characterizes when an extension of prescribed rank can reach a target distance with unrestricted length. [Theorem 3.2](Hermitian/Theorem32.lean) gives a construction with $h+2r\lceil(D-d)/2\rceil$ additional columns, where $h$ is the hull dimension and $r$ is the rank of the appended block. For rank three, [Corollary 3.3](Hermitian/Corollary33.lean) uses [self-orthogonal blocks](Hermitian/QuaternaryBlocks.lean) to reduce this length when the required gain is at least three.

[Proofs by theorem](Hermitian/) · [Proof index](ProofIndex.lean) · [Axiom report](axioms.txt) · [Finite checks](Checks/)

## General proofs

With elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean ProofIndex.lean
```

The 17 declarations in the index depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks

Run `lake build TableChecks` separately. The finite checks use `native_decide` and rely on the Lean compiler. Published bounds and database provenance are external inputs.
