import Hermitian.Distance

/-! Generator rank, appended weights and Hermitian Gram matrices. -/

namespace HermitianLCD

open scoped BigOperators

/-- Put a nonzero entry of the column first. Normalizing the dot product
to one leaves the other two coordinates free. -/
theorem normalized_chart_card {K : Type*} [Field K] [Fintype K]
    (q₁ q₂ q₃ : K) (hq : q₁ ≠ 0) (four : Fintype.card K = 4) :
    Nat.card {x : K × K × K // q₁*x.1 + q₂*x.2.1 + q₃*x.2.2 = 1} = 16 := by
  let e : {x : K × K × K // q₁*x.1 + q₂*x.2.1 + q₃*x.2.2 = 1} ≃ K × K :=
    { toFun := fun x => x.val.2
      invFun := fun y => ⟨((1 - q₂*y.1 - q₃*y.2)/q₁, y), by
        dsimp
        field_simp
        ring⟩
      left_inv := by
        rintro ⟨⟨x,y,z⟩, h⟩
        apply Subtype.ext
        change ((1-q₂*y-q₃*z)/q₁, y, z) = (x,y,z)
        suffices eq : (1-q₂*y-q₃*z)/q₁ = x by rw [eq]
        apply (div_eq_iff hq).mpr
        change q₁*x+q₂*y+q₃*z=1 at h
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, four]


section Generator

variable {K I J S : Type*} [Field K] [Fintype I] [Fintype J] [Fintype S]

theorem extension_parameters_rank (P : Matrix I J K) (B : Matrix I S K)
    (hp : P.rank = Fintype.card I) :
    Fintype.card (J ⊕ S) = Fintype.card J + Fintype.card S ∧
      (Matrix.fromCols P B).rank = Fintype.card I := by
  classical
  refine ⟨Fintype.card_sum, le_antisymm (Matrix.rank_le_card_height _) ?_⟩
  have bound := Matrix.rank_submatrix_le (Sum.inl : J → J ⊕ S) (Equiv.refl I)
    (Matrix.fromCols P B).transpose
  change P.transpose.rank ≤ (Matrix.fromCols P B).transpose.rank at bound
  simpa only [Matrix.rank_transpose, hp] using bound

variable [DecidableEq K]

def wordWeight {T : Type*} [Fintype T] (w : T → K) : ℕ :=
  hammingNorm w

theorem wordWeight_as_sum {T : Type*} [Fintype T] (w : T → K) :
    wordWeight w = ∑ i, if w i = 0 then 0 else 1 := by
  simp [wordWeight, hammingNorm, Finset.card_filter]

/-- For a full-row-rank generator, the minimum over nonzero messages is
the pairwise Hamming minimum of its row space. -/
theorem generator_distance_eq_pairwise (G : Matrix I J K) (full : G.rank = Fintype.card I) :
    sInf (weights (fun u => wordWeight (G.vecMul u)) (fun _ => True)) =
      sInf {d | ∃ x ∈ Set.range G.vecMul, ∃ y ∈ Set.range G.vecMul,
        x ≠ y ∧ hammingDist x y = d} := by
  classical
  have inj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr
    (linearIndependent_iff_card_eq_finrank_span.mpr (full.symm.trans G.rank_eq_finrank_span_row))
  congr 1
  ext d
  constructor
  · rintro ⟨u,hu,_,rfl⟩
    have hz : G.vecMul u ≠ 0 := fun h => hu (inj (by simpa using h))
    exact ⟨G.vecMul u,⟨u,rfl⟩,0,⟨0,by simp⟩,hz,hammingDist_zero_right _⟩
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,hne,rfl⟩
    refine ⟨-u+v,fun h => hne (congrArg G.vecMul (neg_add_eq_zero.mp h)),trivial,?_⟩
    simp only [wordWeight, Matrix.add_vecMul, Matrix.neg_vecMul, hammingDist_eq_hammingNorm]

theorem appended_weight (P : Matrix I J K) (B : Matrix I S K) (u : I → K) :
    wordWeight ((Matrix.fromCols P B).vecMul u) =
      wordWeight (P.vecMul u) + wordWeight (B.vecMul u) := by
  simp only [wordWeight_as_sum]
  rw [Fintype.sum_sum_type]
  rfl

/-- The output triple for an occupied projective partition. A zero representative
may be used for the protected class. The gain is computed from the actual suffix. -/
theorem theorem_3_5_parameters {R X : Type*} [Fintype R] [Nonempty X]
    (P : Matrix I J K) (V : Matrix I R K) (F : Matrix R S K)
    (hp : P.rank = Fintype.card I) (cls : (I → K) → X) (rep : X → R → K)
    (occupied : ∀ x, (weights (fun u => wordWeight (P.vecMul u))
      (fun u => cls u = x)).Nonempty)
    (projective : ∀ u, u ≠ 0 → ∃ l : K, l ≠ 0 ∧ V.vecMul u = l • rep (cls u)) :
    let E := Matrix.fromCols P (V * F)
    (Fintype.card (J ⊕ S), E.rank,
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True))) =
    (Fintype.card J + Fintype.card S, Fintype.card I,
      sInf (Set.range (fun x => sInf (weights (fun u => wordWeight (P.vecMul u))
        (fun u => cls u = x)) + wordWeight (F.vecMul (rep x))))) := by
  dsimp only
  obtain ⟨len, rk⟩ := extension_parameters_rank P (V * F) hp
  rw [len, rk]
  congr 2
  have hw (u : I → K) (hu : u ≠ 0) :
      wordWeight ((Matrix.fromCols P (V * F)).vecMul u) =
      wordWeight (P.vecMul u) + wordWeight (F.vecMul (rep (cls u))) := by
    obtain ⟨l, hl, eq⟩ := projective u hu
    rw [appended_weight, ← Matrix.vecMul_vecMul, eq, Matrix.smul_vecMul]
    simp [wordWeight_as_sum, Pi.smul_apply, smul_eq_mul, hl]
  have sets : weights (fun u => wordWeight ((Matrix.fromCols P (V * F)).vecMul u))
      (fun _ => True) = weights (fun u => wordWeight (P.vecMul u) +
      wordWeight (F.vecMul (rep (cls u)))) (fun _ => True) := by
    ext w
    constructor <;> rintro ⟨u, hu, ht, eq⟩
    · exact ⟨u, hu, ht, (hw u hu).symm.trans eq⟩
    · exact ⟨u, hu, ht, (hw u hu).trans eq⟩
  rw [sets]
  exact exact_distance _ cls (fun x => wordWeight (F.vecMul (rep x)))
    inferInstance occupied

end Generator

section Gram

open Matrix
variable {K I J : Type*} [Field K] [StarRing K]
variable [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype I] [DecidableEq I] in
theorem appended_gram (P : Matrix I J K) {S : Type*} [Fintype S] (B : Matrix I S K) :
    Matrix.fromCols P B * (Matrix.fromCols P B).conjTranspose =
      P * P.conjTranspose + B * B.conjTranspose := by
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]

omit [Fintype I] [DecidableEq I] in
theorem theorem_3_4_paired_gram [CharP K 2] (V : Matrix I J K) :
    Matrix.fromCols V V * (Matrix.fromCols V V).conjTranspose = 0 := by
  rw [appended_gram]
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- A hull basis and an injective pivot block certify the Gram repair step. -/
theorem gram_repair (H : Matrix I I K) (N : Matrix J I K) (W : Matrix I J K)
    (ann : N * H = 0)
    (basis : ∀ z, H.mulVec z = 0 → ∃ y, N.conjTranspose.mulVec y = z)
    (pivot : Function.Injective (N * W).mulVec)
    (dualPivot : Function.Injective (N * W).conjTranspose.mulVec) :
    (H + W * W.conjTranspose).det ≠ 0 := by
  have ker (z) (hz : (H + W * W.conjTranspose).mulVec z = 0) : z = 0 := by
    have h := congrArg N.mulVec hz
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ann, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero] at h
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at h
    have hw : W.conjTranspose.mulVec z = 0 := pivot (by simpa using h)
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, add_zero] at hz
    obtain ⟨y, hy⟩ := basis z hz
    have hy0 : y = 0 := dualPivot (by
      rw [Matrix.mulVec_zero, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hy, hw])
    simpa [hy0] using hy.symm
  have inj : Function.Injective (H + W * W.conjTranspose).mulVec := by
    intro x y eq
    exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.mulVec_sub, eq, sub_self]))
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))

end Gram

end HermitianLCD

namespace HermitianLCD

open scoped BigOperators

alias output_parameters := theorem_3_5_parameters

end HermitianLCD

namespace HermitianLCD

open scoped BigOperators

alias paired_target_distance := theorem_3_4_distance
alias paired_gram := theorem_3_4_paired_gram
alias extension_by_directional_minimum_weights := theorem_3_5_parameters

end HermitianLCD
