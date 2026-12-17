import Hermitian.RankCriterion

/-! Theorem 3.2. Paired extensions of prescribed rank and the rank-three specialization. -/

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

omit [Fintype K] in
/-- Theorem 3.2. Realize any positive target gain allowed by B, using
exactly h + 2 r ceil((D-d)/2) columns. No minimum word of B is required. -/
theorem prescribed_rank_length (G : Matrix I J K) (B : Submodule K (I → K))
    (r d D : ℕ) (gain : d < D) (full : G.rank = Fintype.card I)
    (codim : Module.finrank K ((I → K) ⧸ B) = r)
    (disj : Disjoint B (messageHull G))
    (lower : ∀ u : I → K, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (bound : ∀ u ∈ B, u ≠ 0 → D ≤ wordWeight (G.vecMul u)) :
    ∃ (S : Type) (_ : Fintype S) (A : Matrix I S K),
      Fintype.card S = Module.finrank K (messageHull G) + 2*r*((D-d+1)/2) ∧
      A.rank = r ∧ (∀ u, A.vecMul u = 0 ↔ u ∈ B) ∧
      (fromCols G A).rank = Fintype.card I ∧ messageHull (fromCols G A) = ⊥ ∧
      ∀ u : I → K, u ≠ 0 → D ≤ wordWeight ((fromCols G A).vecMul u) := by
  obtain ⟨V,_,ker⟩ := subcode_projection B r codim
  obtain ⟨S,inst,A,len,same,lcd,dist⟩ := paired_target_length G V d D gain lower
    (fun u hh hz => Submodule.disjoint_def.mp disj u ((ker u).mp hz) hh)
    (fun u hn hz => bound u ((ker u).mp hz) hn)
  have hk : ∀ u, A.vecMul u = 0 ↔ u ∈ B := fun u => (same u).trans (ker u)
  exact ⟨S,inst,A,by simpa using len,(suffix_rank A B hk).trans codim,hk,
    (extension_parameters_rank G A full).2,lcd,dist⟩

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
