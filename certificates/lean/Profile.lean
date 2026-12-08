import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Nat.Lattice

namespace HermitianLCD

open scoped BigOperators

/-- The protected words form the kernel of the map to the new coordinates. -/
theorem theorem_3_1_protected_dimension
    {K C S : Type*} [Field K] [AddCommGroup C] [Module K C]
    [FiniteDimensional K C] [AddCommGroup S] [Module K S]
    (suffix : LinearMap (RingHom.id K) C S) (r : ℕ)
    (rank_eq : Module.finrank K (LinearMap.range suffix) = r) :
    Module.finrank K (LinearMap.ker suffix) = Module.finrank K C - r := by
  have h := suffix.finrank_range_add_finrank_ker
  rw [rank_eq] at h
  omega

section Distance

variable {U X : Type*} [Zero U] [Zero X]
variable (parentWeight : U → ℕ) (direction : U → X)
variable (suffixWeight : X → ℕ)

def weights (accept : U → Prop) : Set ℕ :=
  {w | ∃ u, u ≠ 0 ∧ accept u ∧ parentWeight u = w}

def meets (target : ℕ) : Prop :=
  ∀ u, u ≠ 0 → target ≤ parentWeight u + suffixWeight (direction u)

omit [Zero X] in
/-- A class minimum gives a two-way distance test, including attained equality. -/
theorem class_threshold (accept : U → Prop) (b D : ℕ)
    (hs : (weights parentWeight accept).Nonempty)
    (hb : ∀ u, accept u → suffixWeight (direction u) = b) :
    (∀ u, u ≠ 0 → accept u → D ≤ parentWeight u + suffixWeight (direction u)) ↔
      D ≤ sInf (weights parentWeight accept) + b := by
  constructor
  · intro h
    obtain ⟨u, hu, ha, hw⟩ := Nat.sInf_mem hs
    simpa only [hw, hb u ha] using h u hu ha
  · intro h u hu ha
    rw [hb u ha]
    exact h.trans (Nat.add_le_add_right (Nat.sInf_le (s := weights parentWeight accept) ⟨u, hu, ha, rfl⟩) b)

/-- The protected messages and all nonzero directions jointly determine the distance. -/
theorem profile_threshold (D : ℕ)
    (hs : ∀ x, x ≠ 0 → (weights parentWeight (fun u => direction u = x)).Nonempty)
    (hz : suffixWeight 0 = 0) :
    meets parentWeight direction suffixWeight D ↔
      (∀ u, u ≠ 0 → direction u = 0 → D ≤ parentWeight u) ∧
      (∀ x, x ≠ 0 → D ≤
        sInf (weights parentWeight (fun u => direction u = x)) + suffixWeight x) := by
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · intro u hu h0
      simpa only [h0, hz, Nat.add_zero] using hm u hu
    · intro x hx
      apply (class_threshold parentWeight direction suffixWeight _ _ D (hs x hx)
        (fun u h => congrArg suffixWeight h)).mp
      exact fun u hu _ => hm u hu
  · rintro ⟨h0, hx⟩ u hu
    by_cases he : direction u = 0
    · simpa only [he, hz, Nat.add_zero] using h0 u hu he
    · exact (class_threshold parentWeight direction suffixWeight _ _ D (hs _ he)
        (fun v h => congrArg suffixWeight h)).mpr (hx _ he) u hu rfl

/-- Taking the minimum of the attained class minima gives the global distance.
The index type contains only occupied classes, including the protected class if occupied. -/
theorem exact_distance {I : Type*} (cls : U → I) (gain : I → ℕ)
    (inh : Nonempty I)
    (occupied : ∀ i, (weights parentWeight (fun u => cls u = i)).Nonempty) :
    sInf (weights (fun u => parentWeight u + gain (cls u)) (fun _ => True)) =
      sInf (Set.range (fun i => sInf (weights parentWeight (fun u => cls u = i)) + gain i)) := by
  let m := fun i => sInf (weights parentWeight (fun u => cls u = i)) + gain i
  have witness (i : I) : ∃ u, u ≠ 0 ∧ parentWeight u + gain (cls u) = m i := by
    obtain ⟨u, hu, hc, hw⟩ := Nat.sInf_mem (occupied i)
    exact ⟨u, hu, by simp [m, hc, hw]⟩
  let S := weights (fun u => parentWeight u + gain (cls u)) (fun _ => True)
  have hS : S.Nonempty := by
    obtain ⟨i⟩ := inh
    obtain ⟨u, hu, eq⟩ := witness i
    exact ⟨m i, u, hu, trivial, eq⟩
  change sInf S = sInf (Set.range m)
  apply Nat.le_antisymm
  · obtain ⟨i, hi⟩ := Nat.sInf_mem (Set.range_nonempty (f := m))
    obtain ⟨u, hu, hw⟩ := witness i
    exact Nat.sInf_le (s := S) ⟨u, hu, trivial, hw.trans hi⟩
  · obtain ⟨u, hu, _, hw⟩ := Nat.sInf_mem hS
    rw [← hw]
    exact (Nat.sInf_le (s := Set.range m) ⟨cls u, rfl⟩).trans
      (Nat.add_le_add_right (Nat.sInf_le (s := weights parentWeight
        (fun v => cls v = cls u)) ⟨u, hu, rfl, rfl⟩) _)

/-- The protected minimum survives the paired extension and each
unprotected message gains at least two symbols per pair. -/
theorem theorem_3_4_distance (gain : U → ℕ) (d target m : ℕ)
    (parentMin : ∀ u, u ≠ 0 → d ≤ parentWeight u)
    (onKernel : ∀ u, u ≠ 0 → direction u = 0 →
      target ≤ parentWeight u ∧ gain u = 0)
    (outside : ∀ u, direction u ≠ 0 → 2*m ≤ gain u)
    (enough : target ≤ d + 2*m)
    (attained : ∃ u, u ≠ 0 ∧ direction u = 0 ∧ parentWeight u = target) :
    sInf (weights (fun u => parentWeight u + gain u) (fun _ => True)) = target := by
  obtain ⟨u, hu, hdir, hw⟩ := attained
  have witness : target ∈ weights (fun u => parentWeight u + gain u) (fun _ => True) :=
    ⟨u, hu, trivial, by simp only [hw, (onKernel u hu hdir).2, Nat.add_zero]⟩
  apply le_antisymm (Nat.sInf_le witness)
  obtain ⟨v, hv, _, hval⟩ := Nat.sInf_mem ⟨target, witness⟩
  rw [← hval]
  by_cases hz : direction v = 0
  · exact (onKernel v hv hz).1.trans (Nat.le_add_right _ _)
  · exact enough.trans (Nat.add_le_add (parentMin v hv) (outside v hz))

end Distance

section Length

variable {X J : Type*} [Fintype X] [Fintype J]
variable (A : X → J → ℕ) (a : J → ℕ) (b : X → ℕ)

/-- Every incidence column has a constant number of contributing directions. -/
theorem deficit_length_bound (c : ℕ)
    (hc : ∀ j, ∑ x, A x j = c)
    (hb : ∀ x, b x ≤ ∑ j, A x j * a j) :
    ∑ x, b x ≤ c * ∑ j, a j := by
  calc
    ∑ x, b x ≤ ∑ x, ∑ j, A x j * a j := Finset.sum_le_sum (fun x _ => hb x)
    _ = ∑ j, ∑ x, A x j * a j := Finset.sum_comm
    _ = c * ∑ j, a j := by simp [← Finset.sum_mul, hc, Finset.mul_sum]

/-- The three terms in the rank-three length bound. The integer T may
be the least total deficit over all eligible maximizing subcodes. -/
theorem theorem_3_3_length_bound (T d target : ℕ)
    (capacity : ∀ j, ∑ x, A x j = 16)
    (cover : ∀ x, b x ≤ ∑ j, A x j * a j)
    (total : T ≤ ∑ x, b x)
    (spanLength : 3 ≤ ∑ j, a j)
    (gain : target ≤ d + ∑ j, a j) :
    max 3 (max (target - d) ((T + 15) / 16)) ≤ ∑ j, a j := by
  have h := total.trans (deficit_length_bound A a b 16 capacity cover)
  omega

end Length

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
  ∑ i, if w i = 0 then 0 else 1

theorem appended_weight (P : Matrix I J K) (B : Matrix I S K) (u : I → K) :
    wordWeight ((Matrix.fromCols P B).vecMul u) =
      wordWeight (P.vecMul u) + wordWeight (B.vecMul u) := by
  unfold wordWeight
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
    simp [wordWeight, Pi.smul_apply, smul_eq_mul, hl]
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

#print axioms extension_parameters_rank
#print axioms theorem_3_5_parameters
#print axioms appended_weight
#print axioms exact_distance
#print axioms profile_threshold
#print axioms deficit_length_bound
#print axioms theorem_3_3_length_bound
#print axioms normalized_chart_card
#print axioms theorem_3_4_paired_gram
#print axioms theorem_3_4_distance
#print axioms gram_repair

alias rank_three_length_bound := theorem_3_3_length_bound
alias output_parameters := theorem_3_5_parameters

alias lower_bound_on_appended_length := theorem_3_3_length_bound
alias paired_target_distance := theorem_3_4_distance
alias paired_gram := theorem_3_4_paired_gram
alias extension_by_directional_minimum_weights := theorem_3_5_parameters

end HermitianLCD
