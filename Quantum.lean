import Mathlib
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
namespace HermitianLCD
open Matrix

section Trace
variable {K J : Type} [Field K] [StarRing K] [Fintype J]
def hermitianProduct (x y : J → K) : K := dotProduct x (star y)
def traceProduct (x y : J → K) : K :=
  hermitianProduct x y + star (hermitianProduct x y)

/-- For a quaternary-linear check space, trace commutation with every check
is equivalent to Hermitian orthogonality to every check. -/
theorem trace_orthogonal_iff (S : Submodule K (J → K)) (x : J → K)
    (traceNonzero : ∃ z : K, z + star z ≠ 0) :
    (∀ y ∈ S, traceProduct x y = 0) ↔ (∀ y ∈ S, hermitianProduct x y = 0) := by
  constructor
  · intro comm y hy
    by_contra h
    obtain ⟨z,hz⟩ := traceNonzero
    let a := star (z / hermitianProduct x y)
    have scaled : hermitianProduct x (a • y) = z := by
      unfold hermitianProduct
      change (∑ i, x i * star (a * y i)) = z
      have eq : (∑ i, x i * star (a * y i)) = (∑ i, x i * star (y i)) * star a := by
        rw [Finset.sum_mul]
        simp only [StarMul.star_mul,mul_assoc]
      rw [eq]
      change hermitianProduct x y * star a = z
      simp [a,field]
    have hh := comm (a • y) (S.smul_mem a hy)
    exact hz (by simpa [traceProduct,scaled] using hh)
  · intro h y hy
    simp [traceProduct,h y hy]

end Trace

section Stabilizer
variable {K A : Type} [Field K] [CharP K 2] [AddCommGroup A] [Module K A]
variable (b : LinearMap.BilinForm K A) (S : Submodule K A)

/-- The Bob coordinates record the check itself. -/
def checkGraph : Submodule K (A × S) :=
  LinearMap.range (S.subtype.prod (LinearMap.id : S →ₗ[K] S))

def sharedForm (u v : A × S) : K := b u.1 v.1 + b (u.2 : A) (v.2 : A)

theorem commuting_checks (x y : A × S) (hx : x ∈ checkGraph S) (hy : y ∈ checkGraph S) :
    sharedForm b S x y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact CharTwo.add_self_eq_zero _

omit [CharP K 2] in
theorem alice_error (e : A) :
    ((∀ g ∈ checkGraph S, sharedForm b S (e,0) g = 0) ∧ (e,0) ∉ checkGraph S) ↔
      (∀ s ∈ S, b e s = 0) ∧ e ≠ 0 := by
  have invis : (e,(0 : S)) ∈ checkGraph S ↔ e = 0 := by
    constructor
    · rintro ⟨s,hs⟩
      have h₂ : s = 0 := congrArg Prod.snd hs
      have h₁ : (s : A) = e := congrArg Prod.fst hs
      simpa [h₂] using h₁.symm
    · rintro rfl
      exact Submodule.zero_mem _
  rw [not_congr invis]
  apply and_congr_left
  intro _
  constructor
  · intro h s hs
    have hh := h ((s,⟨s,hs⟩) : A × S) ⟨⟨s,hs⟩,rfl⟩
    simpa [sharedForm] using hh
  · rintro h _ ⟨s,rfl⟩
    change b e s + b 0 (s : A) = 0
    simp [h s s.2]

omit [CharP K 2] in
/-- The minimum weight of an undetectable, non-stabilizing Alice error
equals the minimum weight in the check space's orthogonal complement. -/
theorem stabilizer_distance (wt : A → ℕ) :
    sInf {w | ∃ e, w = wt e ∧ (∀ g ∈ checkGraph S, sharedForm b S (e,0) g = 0) ∧
      (e,0) ∉ checkGraph S} =
    sInf {w | ∃ e, w = wt e ∧ (∀ s ∈ S, b e s = 0) ∧ e ≠ 0} := by
  simp_rw [alice_error b S]
omit [CharP K 2] in
/-- In binary symplectic coordinates a complementary-dual input has a
nondegenerate check space of dimension 2(N-k). The graph consumes N-k
symplectic pairs, leaves k logical qubits, and preserves minimum distance. -/
theorem maximal_entanglement_parameters [FiniteDimensional K A]
    (C : Submodule K A) (hn : b.Nondegenerate) (hr : b.IsRefl)
    (lcd : Disjoint C (b.orthogonal C)) (N k : ℕ) (hk : k ≤ N)
    (ambient : Module.finrank K A = 2*N) (dimC : Module.finrank K C = 2*k)
    (wt : A → ℕ) :
    let H := b.orthogonal C
    (b.restrict H).Nondegenerate ∧ Module.finrank K H = 2*(N-k) ∧
    N + (N-k) - Module.finrank K H = k ∧
    sInf {w | ∃ e, w = wt e ∧ (∀ g ∈ checkGraph H, sharedForm b H (e,0) g = 0) ∧
      (e,0) ∉ checkGraph H} = sInf {w | ∃ e ∈ C, w = wt e ∧ e ≠ 0} := by
  dsimp only
  have dd := b.orthogonal_orthogonal hn hr C
  have hc := (b.isCompl_orthogonal_iff_disjoint hr).mpr lcd
  have dimH := b.finrank_orthogonal hn C
  rw [ambient,dimC] at dimH
  refine ⟨?_,by omega,by omega,?_⟩
  · apply (b.restrict_nondegenerate_iff_isCompl_orthogonal hr).mpr
    rw [dd]
    exact hc.symm
  · rw [stabilizer_distance]
    congr 1
    ext w
    constructor
    · rintro ⟨e,he,hz,hne⟩
      refine ⟨e,?_,he,hne⟩
      rw [← dd]
      exact fun t ht => hr _ _ (hz t ht)
    · rintro ⟨e,hc',he,hne⟩
      rw [← dd] at hc'
      exact ⟨e,he,fun t ht => hr _ _ (hc' t ht),hne⟩

end Stabilizer
end HermitianLCD

namespace HermitianLCD
open Matrix
abbrev BitField := ZMod 2
variable {K J : Type} [Field K] [StarRing K] [Fintype K] [Fintype J]
  [Algebra BitField K] [FiniteDimensional BitField K] [Algebra.IsSeparable BitField K]

noncomputable def binaryForm : LinearMap.BilinForm BitField (J → K) :=
  LinearMap.mk₂ BitField (fun x y => Algebra.trace BitField K (hermitianProduct x y))
    (fun x y z => by simp [hermitianProduct,add_dotProduct])
    (fun a x y => by
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl | rfl <;> simp [hermitianProduct])
    (fun x y z => by simp [hermitianProduct,dotProduct_add])
    (fun a x y => by
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl | rfl <;> simp [hermitianProduct])

omit [Fintype K] in
theorem test_hermitian_space (S : Submodule K (J → K)) (x : J → K) :
    (∀ y ∈ S, binaryForm (K := K) x y = 0) ↔ ∀ y ∈ S, hermitianProduct x y = 0 := by
  constructor
  · intro comm y hy
    by_contra h
    obtain ⟨z,hz⟩ := Algebra.trace_surjective BitField K 1
    let a := star (z / hermitianProduct x y)
    have scaled : hermitianProduct x (a • y) = z := by
      change (∑ i, x i * star (a * y i)) = z
      have eq : (∑ i, x i * star (a * y i)) = (∑ i, x i * star (y i)) * star a := by
        rw [Finset.sum_mul]; simp [StarMul.star_mul,mul_assoc]
      rw [eq]
      change hermitianProduct x y * star a = z
      simp [a,field]
    have hh := comm _ (S.smul_mem a hy)
    change Algebra.trace BitField K _ = 0 at hh
    rw [scaled,hz] at hh
    exact one_ne_zero hh
  · intro h y hy
    change Algebra.trace BitField K _ = _
    simp [h y hy]

omit [StarRing K] [FiniteDimensional BitField K] [Algebra.IsSeparable BitField K] in
theorem quaternary_binary_degree (four : Fintype.card K = 4) : Module.finrank BitField K = 2 := by
  have h := Module.card_eq_pow_finrank (K := BitField) (V := K)
  rw [four,ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2^Module.finrank BitField K = 2^2 from h.symm)

omit [Algebra.IsSeparable BitField K] in
theorem binary_alternating (four : Fintype.card K = 4) (conj : ∀ x : K, star x = x^2) :
    (binaryForm (K := K) (J := J)).IsAlt := by
  intro x
  change Algebra.trace BitField K (∑ j, x j * star (x j)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : x j = 0
  · simp [h]
  · have hp := FiniteField.pow_card_sub_one_eq_one (x j) h
    rw [four] at hp
    rw [conj,mul_comm,← pow_succ,show x j ^ (2+1) = 1 from hp]
    have ht := Algebra.trace_algebraMap (S := K) (1 : BitField)
    simpa [quaternary_binary_degree (K := K) four] using ht

theorem binary_nondegenerate (four : Fintype.card K = 4) (conj : ∀ x : K, star x = x^2) :
    (binaryForm (K := K) (J := J)).Nondegenerate := by
  classical
  have left (x : J → K) (h : ∀ y, binaryForm x y = 0) : x = 0 := by
    have hh := (test_hermitian_space (⊤ : Submodule K (J → K)) x).mp (fun y _ => h y)
    ext i
    simpa [hermitianProduct,dotProduct,Pi.single_apply,apply_ite star,mul_ite] using
      hh (Pi.single i 1) (Submodule.mem_top)
  exact ⟨left,fun y hy => left y (fun x => (binary_alternating (J := J) four conj).isRefl _ _ (hy x))⟩

/-- The binary stabilizer parameters follow directly from the quaternary
LCD condition, dimension and classical Hamming metric. -/
theorem lcd_to_eaqecc (four : Fintype.card K = 4) (conj : ∀ x : K, star x = x^2)
    [DecidableEq K] (C : Submodule K (J → K))
    (lcd : ∀ x ∈ C, (∀ y ∈ C, hermitianProduct x y = 0) → x = 0) :
    let b := binaryForm (K := K) (J := J)
    let H := b.orthogonal (C.restrictScalars BitField)
    let n := Fintype.card J
    let k := Module.finrank K C
    let wt := fun x : J → K => Fintype.card {j // x j ≠ 0}
    (b.restrict H).Nondegenerate ∧ Module.finrank BitField H = 2*(n-k) ∧
    n + (n-k) - Module.finrank BitField H = k ∧
    sInf {w | ∃ e, w = wt e ∧ (∀ g ∈ checkGraph H, sharedForm b H (e,0) g = 0) ∧
      (e,0) ∉ checkGraph H} = sInf {w | ∃ e ∈ C, w = wt e ∧ e ≠ 0} := by
  classical
  let b := binaryForm (K := K) (J := J)
  let B := C.restrictScalars BitField
  have refl := (binary_alternating (J := J) four conj).isRefl
  have disjoint : Disjoint B (b.orthogonal B) := by
    apply Submodule.disjoint_def.mpr
    intro x hx ho
    apply lcd x hx
    exact (test_hermitian_space C x).mp (fun y hy => refl _ _ (ho y hy))
  have deg := quaternary_binary_degree (K := K) four
  have amb := Module.finrank_mul_finrank BitField K (J → K)
  rw [deg,Module.finrank_fintype_fun_eq_card] at amb
  have dimC := Module.finrank_mul_finrank BitField K C
  rw [deg] at dimC
  have le := C.finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at le
  apply maximal_entanglement_parameters b B (binary_nondegenerate four conj) refl
    disjoint _ _ le amb.symm
  exact dimC.symm
end HermitianLCD

#print axioms HermitianLCD.lcd_to_eaqecc
