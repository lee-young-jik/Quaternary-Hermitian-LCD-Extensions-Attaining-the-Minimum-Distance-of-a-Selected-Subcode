import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Nat.Lattice

/-! Coset minima and the distance of an extension. -/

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

end HermitianLCD
