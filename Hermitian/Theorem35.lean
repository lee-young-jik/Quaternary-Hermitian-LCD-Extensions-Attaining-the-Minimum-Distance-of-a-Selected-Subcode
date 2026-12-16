import Hermitian.Theorem31
import Hermitian.Proposition33

/-! Theorem 3.5. Attainable distances and shortest length. -/

namespace HermitianLCD
open Matrix
variable {K I J R : Type} [Field K] [StarRing K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype R]

omit [StarRing K] [Fintype K] [DecidableEq I] in
/-- The protected minimum is an upper bound for every extension that
preserves the selected messages, independently of its appended length. -/
theorem protected_upper_bound {S : Type} [Fintype S] (G : Matrix I J K) (A : Matrix I S K)
    (B : Submodule K (I → K)) (nontriv : B ≠ ⊥)
    (protect : ∀ u ∈ B, A.vecMul u = 0) :
    sInf (weights (fun u => wordWeight ((Matrix.fromCols G A).vecMul u)) (fun _ => True))
       ≤ selectedDistance G B := by
  obtain ⟨u,hu,hB,hd⟩ := (subcode_min_attained G B nontriv).1
  apply Nat.sInf_le
  refine ⟨u,hu,trivial,?_⟩
  change wordWeight ((Matrix.fromCols G A).vecMul u) = selectedDistance G B
  rw [appended_weight, protect u hB]
  simpa [wordWeight] using hd

omit [StarRing K] [DecidableEq I] in
/-- At fixed length the search ranges over finitely many actual suffix matrices. -/
theorem best_at_length (G : Matrix I J K) (V : Matrix I R K) (s : ℕ)
    (admissible : Matrix R (Fin s) K → Prop) (feasible : ∃ F, admissible F) :
    let distance := fun F : Matrix R (Fin s) K =>
      sInf (weights (fun u => wordWeight ((Matrix.fromCols G (V*F)).vecMul u)) (fun _ => True))
    ∃ F, admissible F ∧ IsGreatest (distance '' {F | admissible F}) (distance F) := by
  classical
  dsimp only
  let dist := fun F : Matrix R (Fin s) K =>
    sInf (weights (fun u => wordWeight ((Matrix.fromCols G (V*F)).vecMul u)) (fun _ => True))
  let pool := Finset.univ.filter admissible
  obtain ⟨f,hf⟩ := feasible
  obtain ⟨F,hF,hmax⟩ := pool.exists_max_image dist ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  have ok := (Finset.mem_filter.mp hF).2
  refine ⟨F,ok,⟨F,ok,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

omit [Fintype K] [DecidableEq I] in
theorem shortest_length (G : Matrix I J K) (V : Matrix I R K) (D : ℕ)
    (allowed : (s : ℕ) → Matrix R (Fin s) K → Prop) :
    let lengths : Set ℕ := {s | ∃ F, allowed s F ∧ messageHull (Matrix.fromCols G (V*F)) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → D ≤ wordWeight ((Matrix.fromCols G (V*F)).vecMul u)}
    lengths.Nonempty → IsLeast lengths (sInf lengths) := by
  exact fun h => ⟨Nat.sInf_mem h,fun _ hx => Nat.sInf_le hx⟩
end HermitianLCD
