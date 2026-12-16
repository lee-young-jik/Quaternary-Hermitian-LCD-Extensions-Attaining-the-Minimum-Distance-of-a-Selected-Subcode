import Hermitian.Theorem31

/-! The extension criterion stated using only the parent and a prescribed rank. -/
namespace HermitianLCD
open Matrix
variable {K I J : Type} [Field K] [Fintype I]

/-- Rank of the new block equals codimension of the messages it kills. -/
theorem suffix_rank {S : Type} [Fintype S] (A : Matrix I S K)
    (B : Submodule K (I → K)) (kernel : ∀ u, A.vecMul u = 0 ↔ u ∈ B) :
    A.rank = Module.finrank K ((I → K) ⧸ B) := by
  let f := A.transpose.mulVecLin
  have h : LinearMap.ker f = B := by
    ext u
    change A.transpose.mulVec u = 0 ↔ u ∈ B
    rw [Matrix.mulVec_transpose, kernel]
  rw [← h, ← Matrix.rank_transpose]
  exact f.quotKerEquivRange.finrank_eq.symm

variable [StarRing K] [CharP K 2] [DecidableEq K] [DecidableEq I] [Fintype J]

/-- No bound on the length is imposed. The right side quantifies over
subspaces of the parent message space only. Specialize r to 3 in Section 3. -/
theorem rank_extension_iff (G : Matrix I J K) (r d D : ℕ) (gain : d < D)
    (lower : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u)) :
    (∃ (S : Type) (_ : Fintype S) (A : Matrix I S K), A.rank = r ∧
      messageHull (Matrix.fromCols G A) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → D ≤ wordWeight ((Matrix.fromCols G A).vecMul u)) ↔
    ∃ B : Submodule K (I → K), Module.finrank K ((I → K) ⧸ B) = r ∧
      Disjoint B (messageHull G) ∧
      ∀ u ∈ B, u ≠ 0 → D ≤ wordWeight (G.vecMul u) := by
  constructor
  · rintro ⟨S, inst, A, hr, lcd, dist⟩
    let B := LinearMap.ker A.transpose.mulVecLin
    have ker : ∀ u, A.vecMul u = 0 ↔ u ∈ B := by
      intro u
      change A.vecMul u = 0 ↔ A.transpose.mulVec u = 0
      rw [Matrix.mulVec_transpose]
    obtain ⟨disj, protectedMin⟩ := (unrestricted_target_iff G A d D gain lower).mp
      ⟨S, inst, A, fun _ => Iff.rfl, lcd, dist⟩
    exact ⟨B, (suffix_rank A B ker).symm.trans hr,
      Submodule.disjoint_def.mpr fun u hu hh => disj u hh ((ker u).mpr hu),
      fun u hu hn => protectedMin u hn ((ker u).mpr hu)⟩
  · rintro ⟨B, codim, disj, bound⟩
    obtain ⟨V, _, ker⟩ := subcode_projection B r codim
    obtain ⟨S, inst, A, same, lcd, dist⟩ := (unrestricted_target_iff G V d D gain lower).mpr
      ⟨fun u hh hz => Submodule.disjoint_def.mp disj u ((ker u).mp hz) hh,
       fun u hn hz => bound u ((ker u).mp hz) hn⟩
    exact ⟨S, inst, A, (suffix_rank A B fun u => (same u).trans (ker u)).trans codim, lcd, dist⟩

end HermitianLCD
