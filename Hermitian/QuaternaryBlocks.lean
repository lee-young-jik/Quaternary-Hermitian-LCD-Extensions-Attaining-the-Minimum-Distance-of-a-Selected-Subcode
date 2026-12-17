import Hermitian.Theorem32
import Mathlib.Algebra.Field.MinimalAxioms

/-! Explicit self-orthogonal blocks for Corollary 3.3. -/
namespace HermitianLCD
open Matrix
inductive GF4 where
  | z | e | w | v
  deriving DecidableEq
namespace GF4
instance : Fintype GF4 := ⟨{z,e,w,v}, by intro x; cases x <;> simp⟩
instance : Zero GF4 := ⟨z⟩
instance : One GF4 := ⟨e⟩
instance : Neg GF4 := ⟨id⟩
instance : Add GF4 := ⟨fun
  | z, x | x, z => x
  | e, w | w, e => v
  | e, v | v, e => w
  | w, v | v, w => e
  | _, _ => z⟩
instance : Mul GF4 := ⟨fun
  | z, _ | _, z => z
  | e, x | x, e => x
  | w, w => v
  | v, v => w
  | _, _ => e⟩
instance : Inv GF4 := ⟨fun | w => v | v => w | x => x⟩
instance : Field GF4 := Field.ofMinimalAxioms GF4
  (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) ⟨z,e,by decide⟩
instance : StarRing GF4 where
  star x := x * x
  star_involutive := by intro x; cases x <;> rfl
  star_mul := by decide
  star_add := by decide
instance : CharP GF4 2 := (CharP.charP_iff_prime_eq_zero (R := GF4) Nat.prime_two).2 rfl

def p6 : Matrix (Fin 3) (Fin 6) GF4 :=
  !![e,z,z,e,e,e; z,e,z,e,w,v; z,z,e,e,v,w]

def p9 : Matrix (Fin 3) (Fin 9) GF4 :=
  !![e,e,e,e,e,e,z,z,z; e,w,v,z,z,z,e,e,e; z,z,z,e,w,v,e,w,v]

set_option maxHeartbeats 4000000
theorem gram6 : p6 * p6.conjTranspose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gram9 : p9 * p9.conjTranspose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem blocks_gain (x : Fin 3 → GF4) (hx : x ≠ 0) :
    4 ≤ wordWeight (p6.vecMul x) ∧ 6 ≤ wordWeight (p9.vecMul x) := by
  have test : ∀ a b c : GF4, a ≠ z ∨ b ≠ z ∨ c ≠ z →
      4 ≤ wordWeight (p6.vecMul ![a,b,c]) ∧ 6 ≤ wordWeight (p9.vecMul ![a,b,c]) := by
    decide +kernel
  have eq : ![x 0,x 1,x 2] = x := by ext i; fin_cases i <;> rfl
  rw [← eq]
  apply test
  by_contra! h
  exact hx (by rw [← eq,h.1,h.2.1,h.2.2]; ext i; fin_cases i <;> rfl)
end GF4
end HermitianLCD
