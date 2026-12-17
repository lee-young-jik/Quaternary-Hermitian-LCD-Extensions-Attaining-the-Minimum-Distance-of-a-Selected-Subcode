import Hermitian.Hull

/-! Proposition 3.4. Projective normalization and column multiplicities. -/

namespace HermitianLCD

open scoped BigOperators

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
