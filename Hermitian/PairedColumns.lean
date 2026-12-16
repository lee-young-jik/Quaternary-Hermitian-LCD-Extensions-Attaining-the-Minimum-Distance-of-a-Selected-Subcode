import Hermitian.Generator

/-! Paired columns and the protected subcode. -/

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

end HermitianLCD
