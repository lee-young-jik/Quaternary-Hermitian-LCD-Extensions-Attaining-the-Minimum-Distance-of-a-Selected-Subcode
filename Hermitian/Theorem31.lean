import Hermitian.Hull

/-! Theorem 3.1. Adapted coordinates and the parent criterion. -/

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
section
variable {K I J R : Type} [Field K] [StarRing K] [CharP K 2] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype R]

/-- The paired construction for an arbitrary protected kernel, including
the zero kernel. The length uses the number of columns of V. -/
theorem paired_target_length (G : Matrix I J K) (V : Matrix I R K)
    (d D : ℕ) (gain : d < D)
    (parentMin : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (disj : ∀ u ∈ messageHull G, V.vecMul u = 0 → u = 0)
    (prot : ∀ u : I → K, u ≠ 0 → V.vecMul u = 0 → D ≤ wordWeight (G.vecMul u)) :
    ∃ (S : Type) (_ : Fintype S) (A : Matrix I S K),
      Fintype.card S = Module.finrank K (messageHull G) + 2 * Fintype.card R * ((D-d+1)/2) ∧
      (∀ u, A.vecMul u = 0 ↔ V.vecMul u = 0) ∧
      messageHull (Matrix.fromCols G A) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → D ≤ wordWeight ((Matrix.fromCols G A).vecMul u) := by
    classical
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
    refine ⟨_,inferInstance,A,?_,?_,?_,?_⟩
    · simp [Fintype.card_sum,Fintype.card_prod,m]; ring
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
    obtain ⟨S,inst,A,_,ker,lcd,bound⟩ := paired_target_length G V d D gain parentMin disj prot
    exact ⟨S,inst,A,ker,lcd,bound⟩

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
