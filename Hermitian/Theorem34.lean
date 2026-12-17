import Hermitian.Generator

/-! Theorem 3.5. Lower bounds on the number of appended columns. -/

namespace HermitianLCD

open scoped BigOperators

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

end HermitianLCD

namespace HermitianLCD

open scoped BigOperators

alias rank_three_length_bound := theorem_3_3_length_bound

end HermitianLCD

namespace HermitianLCD

open scoped BigOperators

alias lower_bound_on_appended_length := theorem_3_3_length_bound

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
