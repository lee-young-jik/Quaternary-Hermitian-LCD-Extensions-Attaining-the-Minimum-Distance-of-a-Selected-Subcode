import Hermitian.PairedColumns

/-! Hermitian hull and choice of a maximizing subcode. -/

namespace HermitianLCD

open scoped BigOperators

section HullAndChoice
open Matrix
variable {K I J : Type} [Field K] [StarRing K] [Fintype I] [DecidableEq I] [Fintype J]
/-- The Gram test is equivalent to a zero message hull. -/
theorem lcd_iff_det (G : Matrix I J K) :
    messageHull G = ⊥ ↔ (G * G.conjTranspose).det ≠ 0 := by
  rw [messageHull, LinearMap.ker_eq_bot]
  change Function.Injective (G * G.conjTranspose).vecMul ↔ _
  rw [Matrix.vecMul_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

/-- The entries of the Gram product are the Hermitian products with the
generator rows. Orthogonality to their span is equivalent to vanishing here. -/
theorem mem_hull_iff_orthogonal (G : Matrix I J K) (u : I → K) :
    u ∈ messageHull G ↔
      ∀ v : I → K, dotProduct (G.vecMul u) (star (G.vecMul v)) = 0 := by
  change (G * G.conjTranspose).vecMul u = 0 ↔ _
  constructor
  · intro h v
    rw [Matrix.star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,h,zero_dotProduct]
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    simp only [Matrix.star_vecMul,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul] at hi
    simpa [dotProduct,Pi.single_apply,apply_ite star] using hi

variable [DecidableEq K]
noncomputable def selectedDistance (G : Matrix I J K) (B : Submodule K (I → K)) :=
  sInf (weights (fun u => wordWeight (G.vecMul u)) (fun u => u ∈ B))

omit [StarRing K] [DecidableEq I] in
theorem subcode_min_attained (G : Matrix I J K) (B : Submodule K (I → K)) (hb : B ≠ ⊥) :
    IsLeast (weights (fun u => wordWeight (G.vecMul u)) (fun u => u ∈ B)) (selectedDistance G B) := by
  obtain ⟨u,hu,hn⟩ := (Submodule.ne_bot_iff _).mp hb
  exact ⟨Nat.sInf_mem ⟨_,u,hn,hu,rfl⟩,fun _ hz => Nat.sInf_le hz⟩

omit [StarRing K] [DecidableEq I] in
/-- Select an actual maximizing subspace over a finite alphabet. -/
theorem maximizing_subcode [Fintype K] (G : Matrix I J K) (d : ℕ)
    (eligible : Submodule K (I → K) → Prop) (existsB : ∃ B, eligible B ∧ d < selectedDistance G B) :
    ∃ B, eligible B ∧ d < selectedDistance G B ∧
      ∀ B', eligible B' → selectedDistance G B' ≤ selectedDistance G B := by
  classical
  letI : Finite (Submodule K (I → K)) := Finite.of_injective _ (SetLike.coe_injective : Function.Injective (fun B : Submodule K (I → K) => (B : Set (I → K))))
  letI := Fintype.ofFinite (Submodule K (I → K))
  let A := Finset.univ.filter eligible
  obtain ⟨b,hb,hd⟩ := existsB
  have hm : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  obtain ⟨B,hB,hmax⟩ := A.exists_max_image (selectedDistance G) ⟨b,hm⟩
  exact ⟨B,(Finset.mem_filter.mp hB).2,hd.trans_le (hmax b hm),fun b' hb' =>
    hmax b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩)⟩
end HullAndChoice

end HermitianLCD
