import Hermitian.QuaternaryBlocks
import Hermitian.RankCriterion

/-! Corollary 3.3. Rank-three extension by a self-orthogonal auxiliary code. -/
namespace HermitianLCD
open Matrix GF4

private theorem copies_null {S : Type} [Fintype S] (P : Matrix (Fin 3) S GF4)
    (null : P * P.conjTranspose = 0) (a : ℕ) :
    copies P a * (copies P a).conjTranspose = 0 := by
  ext i j
  have e := congrFun (congrFun null i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at e
  simp [Matrix.mul_apply, copies, Fintype.sum_prod_type, e]

theorem auxiliary_blocks (m : ℕ) (hm : 2 ≤ m) :
    ∃ (S : Type) (_ : Fintype S) (P : Matrix (Fin 3) S GF4),
      Fintype.card S = 3*m ∧ P * P.conjTranspose = 0 ∧
      ∀ x, x ≠ 0 → 2*m ≤ wordWeight (P.vecMul x) := by
  let b := m % 2
  let a := (m - 3*b)/2
  have eq : m = 2*a + 3*b := by unfold a b; omega
  refine ⟨_, inferInstanceAs (Fintype ((Fin a × Fin 6) ⊕ (Fin b × Fin 9))),
    fromCols (copies p6 a) (copies p9 b), ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · rw [appended_gram, copies_null _ gram6, copies_null _ gram9, add_zero]
  · intro x hx
    rw [appended_weight,copies_weight,copies_weight]
    obtain ⟨l,r⟩ := blocks_gain x hx
    exact le_trans (by omega : 2*m ≤ a*4 + b*6)
      (Nat.add_le_add (Nat.mul_le_mul_left a l) (Nat.mul_le_mul_left b r))

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Construct the block directly from a protected message subspace. The target
is its attained minimum, so no upper bound on the output distance is assumed. -/
theorem auxiliary_extension (G : Matrix I J GF4) (B : Submodule GF4 (I → GF4))
    (full : G.rank = Fintype.card I)
    (codim : Module.finrank GF4 ((I → GF4) ⧸ B) = 3)
    (disj : Disjoint B (messageHull G))
    (d target : ℕ) (parentMin : ∀ u : I → GF4, u ≠ 0 → d ≤ wordWeight (G.vecMul u))
    (minimum : IsLeast (weights (fun u => wordWeight (G.vecMul u)) (fun u => u ∈ B)) target) :
    let h := Module.finrank GF4 (messageHull G)
    let m := max 2 ((target-d+1)/2)
    ∃ (T : Type) (_ : Fintype T) (A : Matrix I T GF4),
      let E := fromCols G A
      Fintype.card T = h + 3*m ∧ A.rank = 3 ∧
      (∀ u, A.vecMul u = 0 ↔ u ∈ B) ∧
      E.rank = Fintype.card I ∧ messageHull E = ⊥ ∧
      sInf (weights (fun u => wordWeight (E.vecMul u)) (fun _ => True)) = target := by
  classical
  let h := Module.finrank GF4 (messageHull G)
  let m := max 2 ((target-d+1)/2)
  obtain ⟨S,inst,P,size,orth,gain⟩ := auxiliary_blocks m (le_max_left _ _)
  obtain ⟨V,_,hv⟩ := subcode_projection B 3 codim
  obtain ⟨N,ann,basis,hr⟩ := parent_hull_basis G V (fun u hu hz =>
    Submodule.disjoint_def.mp disj u ((hv u).mp hz) hu)
  obtain ⟨p,hp⟩ := choose_pivot_columns (N*V) (by simpa using hr)
  let W := V.submatrix id p
  let A := fromCols W (V*P)
  have unit : IsUnit (N*W) := hp
  have dual : IsUnit (N*W).conjTranspose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).star
  have det := gram_repair (G*G.conjTranspose) N W ann basis
    (Matrix.mulVec_injective_iff_isUnit.mpr unit) (Matrix.mulVec_injective_iff_isUnit.mpr dual)
  have outside (u) (hu : V.vecMul u ≠ 0) : 2*m ≤ wordWeight (A.vecMul u) := by
    rw [appended_weight, ← Matrix.vecMul_vecMul]
    exact (gain _ hu).trans (Nat.le_add_left _ _)
  have kernel (u) : A.vecMul u = 0 ↔ u ∈ B := by
    rw [← hv]
    constructor
    · intro hz
      by_contra hn
      have hgain := outside u hn
      rw [hz] at hgain
      simp [wordWeight] at hgain
      unfold m at hgain
      omega
    · intro hz
      have hw : W.vecMul u = 0 := funext (fun j => congrFun hz (p j))
      rw [Matrix.vecMul_fromCols, ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul, hw]
      ext j
      cases j <;> rfl
  refine ⟨_, inferInstanceAs (Fintype (Fin h ⊕ S)), A, ?_, (suffix_rank A B kernel).trans codim,
    kernel, (extension_parameters_rank G A full).2, ?_, ?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,size]; rfl
  · apply (lcd_iff_det _).mpr
    have z : (V*P) * (V*P).conjTranspose = 0 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V P, orth,
        Matrix.mul_zero, Matrix.zero_mul]
    rw [appended_gram,appended_gram,z,add_zero]
    exact det
  · simp_rw [appended_weight G A]
    apply theorem_3_4_distance (fun u => wordWeight (G.vecMul u)) V.vecMul
      (fun u => wordWeight (A.vecMul u)) d target m parentMin _ outside
    · unfold m; omega
    · obtain ⟨u,hu,hb,hw⟩ := minimum.1
      exact ⟨u,hu,(hv u).mpr hb,hw⟩
    · intro u hu hz
      have hb := (hv u).mp hz
      exact ⟨minimum.2 ⟨u,hu,hb,rfl⟩, by change wordWeight (A.vecMul u) = 0; rw [(kernel u).mpr hb]; simp [wordWeight]⟩
end HermitianLCD
