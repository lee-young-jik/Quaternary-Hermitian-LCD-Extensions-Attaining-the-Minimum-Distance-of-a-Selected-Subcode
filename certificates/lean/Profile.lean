import Mathlib.FieldTheory.Finite.Basic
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

namespace HermitianLCD
open Matrix
section PairedConstruction
variable {K I J R H : Type} [Field K] [StarRing K] [CharP K 2] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] [Fintype H] [DecidableEq H]

omit [StarRing K] [CharP K 2] [DecidableEq K] in
/-- A full row rank matrix contains a square nonsingular minor on its columns. -/
theorem choose_pivot_columns (A : Matrix H R K) (hr : A.rank = Fintype.card H) :
    ∃ p : H ↪ R, IsUnit (A.submatrix id p) := by
  classical
  obtain ⟨T,f,hf,hspan,hi⟩ := exists_linearIndependent' K A.col
  letI : Fintype T := Fintype.ofInjective f hf
  have card : Fintype.card T = Fintype.card H := by
    rw [← hr,A.rank_eq_finrank_span_cols,← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := Fintype.equivOfCardEq card.symm
  refine ⟨⟨f ∘ e,hf.comp e.injective⟩,Matrix.linearIndependent_cols_iff_isUnit.mp ?_⟩
  exact hi.comp e e.injective

/-- Each column of V occurs once in each copy. -/
def copies (V : Matrix I R K) (m : ℕ) : Matrix I (Fin m × R) K :=
  fun i j => V i j.2

omit [StarRing K] [CharP K 2] [DecidableEq I] in
theorem copies_weight (V : Matrix I R K) (m : ℕ) (u : I → K) :
    wordWeight ((copies V m).vecMul u) = m * wordWeight (V.vecMul u) := by
  classical
  simp [wordWeight_as_sum,Fintype.sum_prod_type,copies,Matrix.vecMul,dotProduct]

omit [StarRing K] [CharP K 2] in
theorem weight_pos {T : Type} [Fintype T] {v : T → K} (hv : v ≠ 0) :
    0 < wordWeight v := by
  exact hammingNorm_pos_iff.mpr hv

/-- Every choice of independent pivot columns gives the stated parameters. -/
theorem paired_extension_with_pivot
    (G : Matrix I J K) (V : Matrix I R K) (N : Matrix H I K)
    (full : G.rank = Fintype.card I)
    (ann : N * (G * G.conjTranspose) = 0)
    (basis : ∀ z, (G * G.conjTranspose).mulVec z = 0 → ∃ y, N.conjTranspose.mulVec y = z)
    (p : H ↪ R) (hp : IsUnit ((N*V).submatrix id p))
    (d target : ℕ) (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (protectedMin : IsLeast (weights (fun u => wordWeight (G.vecMul u))
        (fun u => V.vecMul u = 0)) target) :
    let m := (target-d+1)/2
      let W := V.submatrix id p
      let D := copies V m
      let A := Matrix.fromCols W (Matrix.fromCols D D)
      let E := Matrix.fromCols G A
      Fintype.card (J ⊕ (H ⊕ ((Fin m × R) ⊕ (Fin m × R)))) =
        Fintype.card J + Fintype.card H + 2 * Fintype.card R * m ∧
      E.rank = Fintype.card I ∧ (E * E.conjTranspose).det ≠ 0 ∧
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = target := by
  classical
  dsimp only
  let m := (target-d+1)/2
  let W := V.submatrix id p
  let D := copies V m
  let A := Matrix.fromCols W (Matrix.fromCols D D)
  let E := Matrix.fromCols G A
  have unit : IsUnit (N*W) := hp
  have dual : IsUnit (N*W).conjTranspose := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).star
  have det := gram_repair (G*G.conjTranspose) N W ann basis
    (Matrix.mulVec_injective_iff_isUnit.mpr unit) (Matrix.mulVec_injective_iff_isUnit.mpr dual)
  refine ⟨?_,(extension_parameters_rank G A full).2,?_,?_⟩
  · simp [Fintype.card_sum,Fintype.card_prod]; ring
  · change (E * E.conjTranspose).det ≠ 0
    dsimp only [E,A]
    rw [appended_gram,appended_gram,theorem_3_4_paired_gram,add_zero]
    exact det
  · change sInf (weights (fun u => wordWeight ((Matrix.fromCols G A).vecMul u)) _) = target
    simp_rw [appended_weight]
    apply theorem_3_4_distance (fun u => wordWeight (G.vecMul u)) V.vecMul
      (fun u => wordWeight (A.vecMul u)) d target m parentMin
    · intro u hu hz
      refine ⟨protectedMin.2 ⟨u,hu,hz,rfl⟩,?_⟩
      have hw : W.vecMul u = 0 := funext (fun j => congrFun hz (p j))
      simp only [A,D,appended_weight,copies_weight,hw,hz]
      simp [wordWeight]
    · intro u hu
      have h := weight_pos hu
      simp only [A,D,appended_weight,copies_weight]
      nlinarith
    · dsimp [m]; omega
    · exact protectedMin.1

/-- From the parent hull basis and the full-rank hull image, select actual
columns and append them together with paired copies of V. No distance-gain
or output Gram hypotheses are imposed on the constructed matrix. -/
theorem paired_extension_from_parent
    (G : Matrix I J K) (V : Matrix I R K) (N : Matrix H I K)
    (full : G.rank = Fintype.card I)
    (ann : N * (G * G.conjTranspose) = 0)
    (basis : ∀ z, (G * G.conjTranspose).mulVec z = 0 → ∃ y, N.conjTranspose.mulVec y = z)
    (eligible : (N*V).rank = Fintype.card H)
    (d target : ℕ) (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (protectedMin : IsLeast (weights (fun u => wordWeight (G.vecMul u))
        (fun u => V.vecMul u = 0)) target) :
    let m := (target-d+1)/2
    ∃ p : H ↪ R,
      let W := V.submatrix id p
      let D := copies V m
      let A := Matrix.fromCols W (Matrix.fromCols D D)
      let E := Matrix.fromCols G A
      Fintype.card (J ⊕ (H ⊕ ((Fin m × R) ⊕ (Fin m × R)))) =
        Fintype.card J + Fintype.card H + 2 * Fintype.card R * m ∧
      E.rank = Fintype.card I ∧ (E * E.conjTranspose).det ≠ 0 ∧
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = target := by
  obtain ⟨p,hp⟩ := choose_pivot_columns (N*V) eligible
  exact ⟨p,paired_extension_with_pivot G V N full ann basis p hp d target parentMin protectedMin⟩

end PairedConstruction
#print axioms paired_extension_from_parent

section SelectedSubcode
open Matrix
variable {K I J : Type} [Field K] [StarRing K] [CharP K 2] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J]

/-- Row-coordinate space of the Hermitian hull of the parent. -/
def messageHull (G : Matrix I J K) := LinearMap.ker (G * G.conjTranspose).vecMulLinear

omit [StarRing K] [CharP K 2] [DecidableEq K] in
/-- Annihilate exactly the chosen subcode by taking coordinates on its quotient. -/
theorem subcode_projection (B : Submodule K (I → K)) (r : ℕ)
    (codim : Module.finrank K ((I → K) ⧸ B) = r) :
    ∃ V : Matrix I (Fin r) K, Function.Surjective V.vecMul ∧
      ∀ u, V.vecMul u = 0 ↔ u ∈ B := by
  classical
  let e := (Module.finBasisOfFinrankEq K _ codim).equivFun
  let f := e.toLinearMap.comp B.mkQ
  refine ⟨(LinearMap.toMatrix' f).transpose,?_,?_⟩
  · simpa only [Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec] using
      e.surjective.comp B.mkQ_surjective
  · intro u
    rw [Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec]
    exact e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero B)

omit [CharP K 2] [DecidableEq K] [DecidableEq I] in
/-- Encode a hull basis as a matrix and derive the pivot-rank condition
from the absence of a nonzero protected hull message. -/
theorem parent_hull_basis {R : Type} [Fintype R]
    (G : Matrix I J K) (V : Matrix I R K)
    (disjoint : ∀ u ∈ messageHull G, V.vecMul u = 0 → u = 0) :
    let h := Module.finrank K (messageHull G)
    ∃ N : Matrix (Fin h) I K, N * (G * G.conjTranspose) = 0 ∧
      (∀ z, (G * G.conjTranspose).mulVec z = 0 → ∃ y, N.conjTranspose.mulVec y = z) ∧
      (N * V).rank = h := by
  classical
  let H := messageHull G
  let A := G * G.conjTranspose
  let e := (Module.finBasis K H).equivFun.symm
  let f := H.subtype.comp e.toLinearMap
  let N := (LinearMap.toMatrix' f).transpose
  have hN (y) : N.vecMul y = (e y : I → K) := by
    rw [show N = (LinearMap.toMatrix' f).transpose from rfl,Matrix.vecMul_transpose,
      LinearMap.toMatrix'_mulVec]; rfl
  have member (y) : A.vecMul (N.vecMul y) = 0 := by rw [hN]; exact (e y).property
  have herm : A.conjTranspose = A := by simp [A,Matrix.conjTranspose_mul]
  refine ⟨N,?_,?_,?_⟩
  · ext i j
    have hj := congrFun (member (Pi.single i 1)) j
    simpa only [Matrix.vecMul_vecMul,Matrix.single_vecMul,one_smul,Matrix.zero_apply] using hj
  · intro z hz
    have hs : A.vecMul (star z) = 0 := by
      change A.mulVec z = 0 at hz
      have t := congrArg star hz
      simpa only [Matrix.star_mulVec,herm,star_zero] using t
    let v : H := ⟨star z,hs⟩
    refine ⟨star (e.symm v),?_⟩
    rw [Matrix.mulVec_conjTranspose,star_star,hN,e.apply_symm_apply]
    exact star_star z
  · have ker : LinearMap.ker (N * V).vecMulLinear = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      change (N * V).vecMul y = 0 at hy
      rw [← Matrix.vecMul_vecMul] at hy
      have hz := disjoint _ (member y) hy
      rw [hN] at hz
      exact e.injective (by simpa using (Subtype.ext hz : e y = 0))
    have hi := Matrix.vecMul_injective_iff.mp (LinearMap.ker_eq_bot.mp ker)
    simpa using hi.rank_matrix

/-- For the message subspace of any selected fixed-codimension subcode,
construct the extension directly from the parent and the subspace. -/
theorem selected_subcode_extension_at_rank (r : ℕ) (G : Matrix I J K) (B : Submodule K (I → K))
    (full : G.rank = Fintype.card I)
    (codim : Module.finrank K ((I → K) ⧸ B) = r)
    (disj : Disjoint B (messageHull G))
    (d target : ℕ) (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (minimum : IsLeast (weights (fun u => wordWeight (G.vecMul u)) (fun u => u ∈ B)) target) :
    let h := Module.finrank K (messageHull G)
    let m := (target-d+1)/2
    ∃ V : Matrix I (Fin r) K, Function.Surjective V.vecMul ∧
      (∀ u, V.vecMul u = 0 ↔ u ∈ B) ∧ ∃ p : Fin h ↪ Fin r,
      let D := copies V m
      let E := Matrix.fromCols G (Matrix.fromCols (V.submatrix id p) (Matrix.fromCols D D))
      Fintype.card (J ⊕ (Fin h ⊕ ((Fin m × Fin r) ⊕ (Fin m × Fin r)))) =
        Fintype.card J + h + 2*r*m ∧ E.rank = Fintype.card I ∧
      (E * E.conjTranspose).det ≠ 0 ∧
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = target := by
  obtain ⟨V,hs,hv⟩ := subcode_projection B r codim
  obtain ⟨N,hn,hb,hr⟩ := parent_hull_basis G V (fun u hu hz =>
    Submodule.disjoint_def.mp disj u ((hv u).mp hz) hu)
  have hm : IsLeast (weights (fun u => wordWeight (G.vecMul u)) (fun u => V.vecMul u = 0)) target := by
    simpa only [hv] using minimum
  obtain ⟨p,hlen,hrank,hdet,hdist⟩ := paired_extension_from_parent G V N full hn hb (by simpa using hr) d target parentMin hm
  exact ⟨V,hs,hv,p,by simpa using hlen,hrank,hdet,hdist⟩

/-- For the message subspace of any selected codimension-three subcode,
construct the extension directly from the parent and the subspace. -/
theorem selected_subcode_extension (G : Matrix I J K) (B : Submodule K (I → K))
    (full : G.rank = Fintype.card I)
    (codim : Module.finrank K ((I → K) ⧸ B) = 3)
    (disj : Disjoint B (messageHull G))
    (d target : ℕ) (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (minimum : IsLeast (weights (fun u => wordWeight (G.vecMul u)) (fun u => u ∈ B)) target) :
    let h := Module.finrank K (messageHull G)
    let m := (target-d+1)/2
    ∃ V : Matrix I (Fin 3) K, Function.Surjective V.vecMul ∧
      (∀ u, V.vecMul u = 0 ↔ u ∈ B) ∧ ∃ p : Fin h ↪ Fin 3,
      let D := copies V m
      let E := Matrix.fromCols G (Matrix.fromCols (V.submatrix id p) (Matrix.fromCols D D))
      Fintype.card (J ⊕ (Fin h ⊕ ((Fin m × Fin 3) ⊕ (Fin m × Fin 3)))) =
        Fintype.card J + h + 6*m ∧ E.rank = Fintype.card I ∧
      (E * E.conjTranspose).det ≠ 0 ∧
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = target := by
  exact selected_subcode_extension_at_rank 3 G B full codim disj d target parentMin minimum

#print axioms selected_subcode_extension
end SelectedSubcode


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


section ColumnSelection
open Matrix
variable {K I J R Q : Type} [Field K] [Fintype I] [Fintype J] [Fintype R] [Fintype Q]

/-- Columns indexed by a direction and one of its requested copies. -/
def multColumns (q : Q → R → K) (a : Q → ℕ) : Matrix R (Σ j, Fin (a j)) K :=
  fun i s => q s.1 i

omit [Fintype R] [Fintype Q] in
theorem multColumns_span (q : Q → R → K) (a : Q → ℕ) :
    Submodule.span K (Set.range (multColumns q a).col) =
      Submodule.span K (q '' {j | 0 < a j}) := by
  congr 1
  ext x
  constructor
  · rintro ⟨⟨j,s⟩,rfl⟩
    exact ⟨j,Nat.zero_lt_of_lt s.isLt,rfl⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨j,⟨0,h⟩⟩,rfl⟩

variable [DecidableEq K]
theorem multColumns_weight (q : Q → R → K) (a : Q → ℕ) (x : R → K) :
    wordWeight ((multColumns q a).vecMul x) =
      ∑ j, if dotProduct x (q j) = 0 then 0 else a j := by
  classical
  simp only [wordWeight_as_sum]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ _ : Fin (a j), if dotProduct x (q j) = 0 then (0 : ℕ) else 1) = _
  split <;> simp_all

variable [StarRing K] [CharP K 2]
omit [DecidableEq K] [Fintype R] in
theorem multColumns_gram (q : Q → R → K) (a : Q → ℕ) (i j : R) :
    let F := multColumns q a
    (F * F.conjTranspose) i j =
      ∑ z, (a z % 2) • (q z i * star (q z j)) := by
  classical
  dsimp only
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ _ : Fin (a z), q z i * star (q z j)) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have h : a z = a z % 2 + (a z / 2) * 2 := by omega
  conv_lhs => rw [h,add_nsmul,mul_nsmul,two_nsmul,CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
/-- The three independent tests on multiplicities certify the actual
matrix built from them: distance, nonsingular Gram matrix, and span. -/
theorem column_selection_iff [DecidableEq I]
    (G : Matrix I J K) (V : Matrix I R K) (q : Q → R → K) (a : Q → ℕ)
    (surj : Function.Surjective V.vecMul) (D : ℕ)
    (protect : ∀ u : I → K, u ≠ 0 → V.vecMul u = 0 → D ≤ wordWeight (G.vecMul u)) :
    let F := multColumns q a
    let E := Matrix.fromCols G (V * F)
    ((∀ u : I → K, u ≠ 0 → D ≤ wordWeight (E.vecMul u)) ∧ messageHull E = ⊥ ∧
      Submodule.span K (Set.range F.col) = ⊤) ↔
    ((∀ x : R → K, x ≠ 0 →
        D - sInf (weights (fun u => wordWeight (G.vecMul u)) (fun u => V.vecMul u = x)) ≤
          ∑ j, if dotProduct x (q j) = 0 then 0 else a j) ∧
      (G * G.conjTranspose + V * (F * F.conjTranspose) * V.conjTranspose).det ≠ 0 ∧
      Submodule.span K (q '' {j | 0 < a j}) = ⊤) := by
  classical
  dsimp only
  let F := multColumns q a
  have occupied (x : R → K) (hx : x ≠ 0) :
      (weights (fun u => wordWeight (G.vecMul u)) (fun u => V.vecMul u = x)).Nonempty := by
    obtain ⟨u,hu⟩ := surj x
    exact ⟨_,u,fun h => hx (by simpa [h] using hu.symm),hu,rfl⟩
  have prof := profile_threshold (fun u => wordWeight (G.vecMul u)) V.vecMul
    (fun x => wordWeight (F.vecMul x)) D occupied (by simp [wordWeight])
  simp only [appended_weight,← Matrix.vecMul_vecMul,lcd_iff_det,appended_gram,
    Matrix.conjTranspose_mul,Matrix.mul_assoc,multColumns_span]
  change (meets (fun u => wordWeight (G.vecMul u)) V.vecMul (fun x => wordWeight (F.vecMul x)) D ∧ _) ↔ _
  rw [prof]
  simp only [F,multColumns_weight] at *
  constructor
  · rintro ⟨⟨_,hg⟩,ht⟩
    exact ⟨fun x hx => by have := hg x hx; omega,ht⟩
  · rintro ⟨hg,ht⟩
    exact ⟨⟨protect,fun x hx => by have := hg x hx; omega⟩,ht⟩
end ColumnSelection

end HermitianLCD

namespace HermitianLCD
open Matrix
section
variable {K I J R : Type} [Field K] [StarRing K] [CharP K 2] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype R]

/-- For positive gain, the parent test is both necessary and sufficient.
The witnessing appended block kills precisely the protected messages. -/
theorem unrestricted_target_iff (G : Matrix I J K) (V : Matrix I R K)
    (d D : ℕ) (gain : d < D)
    (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u)) :
    (∃ (S : Type) (_ : Fintype S) (A : Matrix I S K),
      (∀ u, A.vecMul u = 0 ↔ V.vecMul u = 0) ∧
      messageHull (Matrix.fromCols G A) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → D ≤ wordWeight ((Matrix.fromCols G A).vecMul u)) ↔
    (∀ u ∈ messageHull G, V.vecMul u = 0 → u = 0) ∧
    (∀ u : I → K, u ≠ 0 → V.vecMul u = 0 → D ≤ wordWeight (G.vecMul u)) := by
  classical
  constructor
  · rintro ⟨S,inst,A,ha,lcd,dist⟩
    constructor
    · intro u hu hv
      have hA := (ha u).2 hv
      change (G * G.conjTranspose).vecMul u = 0 at hu
      have he : u ∈ messageHull (Matrix.fromCols G A) := by
        change ((Matrix.fromCols G A) * (Matrix.fromCols G A).conjTranspose).vecMul u = 0
        rw [appended_gram,Matrix.vecMul_add,hu,← Matrix.vecMul_vecMul, hA]
        simp
      simpa [lcd] using he
    · intro u hu hv
      have he := dist u hu
      rw [appended_weight, (ha u).2 hv] at he
      simpa [wordWeight] using he
  · rintro ⟨disj,prot⟩
    obtain ⟨N,ann,basis,hr⟩ := parent_hull_basis G V disj
    obtain ⟨p,hp⟩ := choose_pivot_columns (N*V) (by simpa using hr)
    let W := V.submatrix id p
    let m := (D-d+1)/2
    let P := copies V m
    let A := Matrix.fromCols W (Matrix.fromCols P P)
    have hu : IsUnit (N*W) := hp
    have hd : IsUnit (N*W).conjTranspose := by
      rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).star
    have det := gram_repair (G*G.conjTranspose) N W ann basis
      (Matrix.mulVec_injective_iff_isUnit.mpr hu) (Matrix.mulVec_injective_iff_isUnit.mpr hd)
    have pm : 0 < m := by dsimp [m]; omega
    refine ⟨_,inferInstance,A,?_,?_,?_⟩
    · intro u
      constructor
      · intro h
        ext j
        have h0 := congrFun h (Sum.inr (Sum.inl ((⟨0,pm⟩ : Fin m),j)))
        exact h0
      · intro h
        ext j
        rcases j with j | j
        · exact congrFun h (p j)
        · rcases j with j | j <;> exact congrFun h j.2
    · rw [lcd_iff_det]
      dsimp only [A]
      rw [appended_gram,appended_gram,theorem_3_4_paired_gram,add_zero]
      exact det
    · intro u h
      simp only [A,P,appended_weight,copies_weight]
      by_cases hv : V.vecMul u = 0
      · have := prot u h hv
        omega
      · have hw := weight_pos hv
        have hparent := parentMin u h
        have hgain : D ≤ d + 2*m := by dsimp [m]; omega
        nlinarith

/-- Full message rank leaves no protected nonzero words. Every threshold
is therefore reached by some Hermitian LCD extension. -/
theorem full_rank_unbounded (G : Matrix I J K) (V : Matrix I R K)
    (inj : Function.Injective V.vecMul) (T : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (A : Matrix I S K),
      messageHull (Matrix.fromCols G A) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → T ≤ wordWeight ((Matrix.fromCols G A).vecMul u) := by
  have hz (u : I → K) (h : V.vecMul u = 0) : u = 0 :=
    inj (by simpa using h)
  obtain ⟨S,inst,A,_,lcd,dist⟩ := (unrestricted_target_iff G V 0 (T+1)
    (by omega) (fun _ _ => Nat.zero_le _)).2
      ⟨fun u _ h => hz u h,fun u hu h => (hu (hz u h)).elim⟩
  exact ⟨S,inst,A,lcd,fun u hu => (Nat.le_succ _).trans (dist u hu)⟩

end
end HermitianLCD

namespace HermitianLCD
open Matrix
variable {K I R J : Type} [Field K] [DecidableEq I] [Fintype I] [Fintype R] [Fintype J]

/-- In adapted message coordinates the projection is exactly (0,I). -/
theorem adapted_coordinates (V : Matrix I R K) (hs : Function.Surjective V.vecMul) :
    let f := Matrix.toLin' V.transpose
    ∃ e : (LinearMap.ker f × (R → K)) ≃ₗ[K] (I → K),
      (∀ x, V.vecMul (e x) = x.2) ∧ ∀ b, e (b,0) = b.1 := by
  classical
  let f := Matrix.toLin' V.transpose
  have hf (u) : f u = V.vecMul u := by simp [f,Matrix.mulVec_transpose]
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by simpa only [Function.Surjective,hf] using hs))
  have right (v) : f (g v) = v := LinearMap.congr_fun hg v
  let forward : (LinearMap.ker f × (R → K)) →ₗ[K] (I → K) :=
    (LinearMap.ker f).subtype.comp (LinearMap.fst _ _ _) + g.comp (LinearMap.snd _ _ _)
  have value (x : LinearMap.ker f × (R → K)) : forward x = x.1.1 + g x.2 := rfl
  have projection (x) : f (forward x) = x.2 := by rw [value,map_add,x.1.2,right,zero_add]
  have inject : Function.Injective forward := by
    intro x y h
    have h₂ : x.2 = y.2 := (projection x).symm.trans ((congrArg f h).trans (projection y))
    apply Prod.ext _ h₂
    apply Subtype.ext
    rw [value,value,h₂] at h
    exact add_right_cancel h
  have surject : Function.Surjective forward := by
    intro u
    refine ⟨(⟨u-g (f u),?_⟩,f u),?_⟩
    · change f _ = 0
      rw [map_sub,right,sub_self]
    · rw [value]
      exact sub_add_cancel _ _
  refine ⟨LinearEquiv.ofBijective forward ⟨inject,surject⟩,?_,?_⟩
  · exact fun x => (hf _).symm.trans (projection x)
  · intro b
    change forward (b,0) = _
    rw [value]
    simp

variable [StarRing K] [DecidableEq K]

/-- Embed any full-rank seed by adding exactly k coordinates. The columns
repairing its Gram matrix are followed by zeros to reach the prescribed length. -/
theorem seed_bound (G : Matrix I J K) (full : G.rank = Fintype.card I) :
    ∃ (S : Type) (_ : Fintype S) (A : Matrix I S K),
      Fintype.card S = Fintype.card I ∧ (Matrix.fromCols G A).rank = Fintype.card I ∧
      messageHull (Matrix.fromCols G A) = ⊥ ∧
      ∀ u, wordWeight (G.vecMul u) ≤ wordWeight ((Matrix.fromCols G A).vecMul u) := by
  classical
  let V : Matrix I I K := 1
  obtain ⟨N,ann,basis,hr⟩ := parent_hull_basis G V (fun u _ h => by simpa [V] using h)
  obtain ⟨p,hp⟩ := choose_pivot_columns (N*V) (by simpa using hr)
  let W := V.submatrix id p
  have unit : IsUnit (N*W) := hp
  have dual : IsUnit (N*W).conjTranspose := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).star
  have det := gram_repair (G*G.conjTranspose) N W ann basis
    (Matrix.mulVec_injective_iff_isUnit.mpr unit) (Matrix.mulVec_injective_iff_isUnit.mpr dual)
  let Z : Matrix I (Fin (Fintype.card I - Module.finrank K (messageHull G))) K := 0
  let A := Matrix.fromCols W Z
  refine ⟨_,inferInstance,A,?_,(extension_parameters_rank G A full).2,?_,?_⟩
  · have le := Fintype.card_le_of_injective p p.injective
    simp only [Fintype.card_fin] at le
    simp [Fintype.card_sum,le]
  · rw [lcd_iff_det]
    simpa [A,Z,appended_gram] using det
  · intro u
    rw [appended_weight]
    omega
end HermitianLCD

namespace HermitianLCD
open Matrix
/-- Each projective direction with nonzero dot product has one representative
whose dot product is one. The normalized fiber has exactly q^(r-1) elements. -/
theorem normalized_fiber_card {K R : Type} [Field K] [Fintype K] [Fintype R]
    (v : R → K) (hv : v ≠ 0) :
    Nat.card {x : R → K // dotProduct x v = 1} = Fintype.card K ^ (Fintype.card R-1) := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let f : (R → K) →ₗ[K] K :=
    { toFun := fun x => dotProduct x v
      map_add' := fun x y => add_dotProduct x y v
      map_smul' := fun c x => smul_dotProduct c x v }
  let a : R → K := Pi.single p (v p)⁻¹
  have ha : f a = 1 := by simp [f,a, dotProduct,Pi.single_apply,ite_mul,hp]
  have sur : Function.Surjective f := fun b => ⟨b • a,by rw [map_smul,ha]; simp⟩
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur] at hd
  simp at hd
  let e : {x : R → K // dotProduct x v = 1} ≃ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1-a,by change f (x.1-a) = 0; rw [map_sub,show f x.1 = 1 from x.2,ha,sub_self]⟩
      invFun := fun x => ⟨x.1+a,by change f (x.1+a) = 1; rw [map_add,x.2,ha,zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr e, Nat.card_congr (Module.finBasis K (LinearMap.ker f)).equivFun.toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  congr 1
  omega

theorem unique_hit_representative {K R : Type} [Field K] [Fintype R]
    (x v : R → K) (h : dotProduct x v ≠ 0) :
    ∃! c : K, dotProduct (c • x) v = 1 := by
  refine ⟨(dotProduct x v)⁻¹,?_,?_⟩
  · simp [smul_dotProduct,h]
  · intro c hc
    rw [smul_dotProduct] at hc
    change c * dotProduct x v = 1 at hc
    exact (eq_div_iff h).mpr hc |>.trans (one_div _)
end HermitianLCD

namespace HermitianLCD
open Matrix
variable {K I J : Type} [Field K] [StarRing K] [Fintype K] [Fintype J] [Fintype I] [DecidableEq K]

omit [Fintype J] [Fintype I] [DecidableEq K] in
theorem quaternary_unit_norm (four : Fintype.card K = 4) (conj : ∀ x : K, star x = x^2)
    (a : K) (h : a ≠ 0) : a * star a = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one a h
  rw [four] at this
  rw [conj,mul_comm,← pow_succ]
  exact this

/-- Scaling each column by a nonzero quaternary symbol preserves the Gram
matrix and every message weight, including after projective normalization. -/
theorem normalize_columns (G : Matrix I J K) (a : J → K)
    (nonzero : ∀ j, a j ≠ 0) (four : Fintype.card K = 4) (conj : ∀ x : K, star x = x^2) :
    let F : Matrix I J K := fun i j => G i j * a j
    F * F.conjTranspose = G * G.conjTranspose ∧
      ∀ u : I → K, wordWeight (F.vecMul u) = wordWeight (G.vecMul u) := by
  classical
  dsimp only
  constructor
  · ext i k
    apply Finset.sum_congr rfl
    intro j _
    change (G i j * a j) * star (G k j * a j) = G i j * star (G k j)
    rw [StarMul.star_mul]
    calc
      _ = (G i j * star (G k j)) * (a j * star (a j)) := by ring
      _ = _ := by rw [quaternary_unit_norm four conj _ (nonzero j),mul_one]
  · intro u
    simp only [wordWeight_as_sum]
    apply Finset.sum_congr rfl
    intro j _
    have eq : (∑ i, u i * (G i j * a j)) = (∑ i, u i * G i j) * a j := by
      rw [Finset.sum_mul]
      simp [mul_assoc]
    simp only [Matrix.vecMul,dotProduct,eq,mul_eq_zero,nonzero,or_false]
end HermitianLCD

namespace HermitianLCD
open Matrix
variable {K R S Q : Type} [Field K] [Fintype S] [Fintype Q]
/-- Every nonzero column has a nonzero scalar and a representative on its
projective line. Grouping these representatives gives actual multiplicities
and a permutation of the appended coordinates. -/
theorem group_columns (F : Matrix R S K) (q : Q → R → K)
    (cover : ∀ x : R → K, x ≠ 0 → ∃ j : Q, ∃ a : K, a ≠ 0 ∧ a • x = q j)
    (nz : ∀ i, F.col i ≠ 0) :
    ∃ (a : Q → ℕ) (c : S → K) (p : (Σ j, Fin (a j)) ≃ S),
      (∀ i, c i ≠ 0) ∧ Fintype.card S = ∑ j, a j ∧
      ∀ i j, F i (p j) * c (p j) = multColumns q a i j := by
  classical
  choose f c hc he using fun i => cover _ (nz i)
  let a := fun j => Fintype.card {i : S // f i = j}
  let e (j : Q) := (Fintype.equivFin {i : S // f i = j}).symm
  let p := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)
  refine ⟨a,c,p,hc,by simpa [a] using (Fintype.card_congr p).symm,?_⟩
  rintro i ⟨j,l⟩
  have h := congrFun (he ((e j l).1)) i
  change c _ * F i _ = q _ i at h
  rw [(e j l).2] at h
  exact (mul_comm _ _).trans h

theorem multiplicity_length (a : Q → ℕ) :
    Fintype.card (Σ j, Fin (a j)) = ∑ j, a j := by simp
end HermitianLCD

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

namespace HermitianLCD
open Matrix
variable {K H R : Type} [Field K] [Fintype H] [Fintype R]

noncomputable def scanPivots (A : Matrix H R K) (s : Set R) : List R → Set R
  | [] => s
  | j::js => by
      classical
      exact scanPivots A (if A.col j ∈ Submodule.span K (A.col '' s) then s else insert j s) js

omit [Fintype H] [Fintype R] in
theorem scanPivots_spec (A : Matrix H R K) (s : Set R) (js : List R)
    (hi : LinearIndepOn K A.col s) :
    let t := scanPivots A s js
    LinearIndepOn K A.col t ∧ s ⊆ t ∧
    ∀ j ∈ js, A.col j ∈ Submodule.span K (A.col '' t) := by
  classical
  induction js generalizing s with
  | nil => exact ⟨hi,Set.Subset.rfl,by simp⟩
  | cons j js ih =>
    simp only [scanPivots]
    split
    next h =>
      obtain ⟨ind,ss,cover⟩ := ih s hi
      refine ⟨ind,ss,?_⟩
      intro a hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Submodule.span_mono (Set.image_mono ss) h
      · exact cover _ hm
    next h =>
      have hi' := (linearIndepOn_insert_iff).2 ⟨hi,fun hv => (h hv).elim⟩
      obtain ⟨ind,ss,cover⟩ := ih (insert j s) hi'
      refine ⟨ind,(Set.subset_insert _ _).trans ss,?_⟩
      intro a hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Submodule.subset_span ⟨_,ss (Set.mem_insert _ _),rfl⟩
      · exact cover _ hm

theorem scanned_pivot_minor [DecidableEq H] (A : Matrix H R K) (js : List R)
    (all : ∀ j, j ∈ js) (rank : A.rank = Fintype.card H) :
    ∃ p : H ↪ R, Set.range p = scanPivots A ∅ js ∧ IsUnit (A.submatrix id p) := by
  classical
  let t := scanPivots A ∅ js
  obtain ⟨hi,_,cover⟩ := scanPivots_spec A ∅ js (by simp)
  let f : t → R := Subtype.val
  have hv : LinearIndependent K (A.col ∘ f) := hi
  have span : Submodule.span K (Set.range (A.col ∘ f)) = Submodule.span K (Set.range A.col) := by
    rw [Set.range_comp,Subtype.range_coe_subtype]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact cover j (all j)
  have card : Fintype.card t = Fintype.card H := by
    rw [← rank,A.rank_eq_finrank_span_cols,← span]
    exact linearIndependent_iff_card_eq_finrank_span.mp hv
  let e := Fintype.equivOfCardEq card.symm
  let p : H ↪ R := ⟨f ∘ e,Subtype.val_injective.comp e.injective⟩
  refine ⟨p,?_,Matrix.linearIndependent_cols_iff_isUnit.mp (hv.comp e e.injective)⟩
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).2
  · intro h
    exact ⟨e.symm ⟨j,h⟩,congrArg f (e.apply_symm_apply _)⟩
end HermitianLCD

namespace HermitianLCD
open Matrix
variable {K I J : Type} [Field K] [StarRing K] [CharP K 2] [Fintype K]
  [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype J]

def admissibleSubspace (G : Matrix I J K) (B : Submodule K (I → K)) : Prop :=
  Module.finrank K ((I → K) ⧸ B) = 3 ∧ B ≠ ⊥ ∧ Disjoint B (messageHull G)

/-- Start from the eligible parent alone. Choose a maximizing protected
subspace, construct the projected columns, and obtain the LCD code at its
minimum distance. -/
theorem maximizing_parent_extension (G : Matrix I J K) (d : ℕ)
    (full : G.rank = Fintype.card I)
    (lower : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (eligible : ∃ B, admissibleSubspace G B ∧ d < selectedDistance G B) :
    ∃ B, admissibleSubspace G B ∧ d < selectedDistance G B ∧
      (∀ B', admissibleSubspace G B' → selectedDistance G B' ≤ selectedDistance G B) ∧
      ∃ V : Matrix I (Fin 3) K, Function.Surjective V.vecMul ∧
      (∀ u, V.vecMul u = 0 ↔ u ∈ B) ∧
      let h := Module.finrank K (messageHull G)
      let m := (selectedDistance G B-d+1)/2
      ∃ p : Fin h ↪ Fin 3,
        let D := copies V m
        let A := Matrix.fromCols (V.submatrix id p) (Matrix.fromCols D D)
        let E := Matrix.fromCols G A
        Fintype.card (J ⊕ (Fin h ⊕ ((Fin m × Fin 3) ⊕ (Fin m × Fin 3)))) =
          Fintype.card J + h + 6*m ∧ E.rank = Fintype.card I ∧ messageHull E = ⊥ ∧
          (∀ u ∈ B, A.vecMul u = 0) ∧
          sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = selectedDistance G B := by
  obtain ⟨B,hB,hgain,hmax⟩ := maximizing_subcode G d (admissibleSubspace G) eligible
  obtain ⟨V,sur,kernel,p,len,rk,gram,dist⟩ := selected_subcode_extension G B full hB.1 hB.2.2
    d _ lower (subcode_min_attained G B hB.2.1)
  refine ⟨B,hB,hgain,hmax,V,sur,kernel,p,len,rk,(lcd_iff_det _).mpr gram,?_,dist⟩
  intro u hu
  have hz := (kernel u).2 hu
  ext j
  rcases j with j | j
  · exact congrFun hz (p j)
  · rcases j with j | j <;> exact congrFun hz j.2

#print axioms maximizing_parent_extension
end HermitianLCD

namespace HermitianLCD
open Matrix
variable {K I J S : Type} [Field K] [StarRing K] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] in
theorem zero_padding (G : Matrix I J K) (full : G.rank = Fintype.card I) :
    let E := Matrix.fromCols G (0 : Matrix I S K)
    E.rank = Fintype.card I ∧ messageHull E = messageHull G ∧
    ∀ u, wordWeight (E.vecMul u) = wordWeight (G.vecMul u) := by
  refine ⟨(extension_parameters_rank G _ full).2,?_,?_⟩
  · ext u
    change (((Matrix.fromCols G (0 : Matrix I S K)) * _).vecMul u = 0) ↔ _
    simp [appended_gram,messageHull]
  · intro u
    rw [appended_weight]
    simp [wordWeight]

end HermitianLCD
