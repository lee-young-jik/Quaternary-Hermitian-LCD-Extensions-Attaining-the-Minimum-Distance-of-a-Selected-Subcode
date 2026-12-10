import Mathlib

/-! Hamming weight of an integer stored in little-endian bytes. -/
namespace PackedWeight
def byteWeights : Array Nat :=
  (Array.range 256).map fun x => ((BitVec.ofNat 8 x).cpop).toNat

def wt (x : Nat) : Nat :=
  if x = 0 then 0 else byteWeights[x%256]! + wt (x/256)
termination_by x
decreasing_by omega

private theorem bit_sum {w : ℕ} (x : BitVec w) (n acc : ℕ) :
    x.cpopNatRec n acc = acc + ∑ i ∈ Finset.range n, (x.getLsbD i).toNat := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec]
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, ih, Finset.sum_range_succ]
    omega

private theorem byte_weight (b : Fin 256) : byteWeights[b.val]! =
    ∑ i ∈ Finset.range 8, (b.val.testBit i).toNat := by
  have size : b.val < byteWeights.size := by simp [byteWeights]
  rw [getElem!_pos byteWeights b.val size]
  simp only [byteWeights, Array.getElem_map, Array.getElem_range, BitVec.toNat_cpop,
    bit_sum, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp [BitVec.getLsbD]

theorem wt_eq_sum (m x : ℕ) (hx : x < 256 ^ m) :
    wt x = ∑ i ∈ Finset.range (8*m), (x.testBit i).toNat := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    simp [wt]
  | succ m ih =>
    by_cases hz : x = 0
    · subst x
      simp [wt]
    have hq : x/256 < 256^m := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hx)
    rw [wt, if_neg hz, ih _ hq, Nat.mul_succ, Nat.add_comm (8*m), Finset.sum_range_add]
    congr 1
    · rw [byte_weight ⟨x%256, Nat.mod_lt _ (by decide)⟩]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      change ((x % 2^8).testBit i).toNat = _
      rw [Nat.testBit_mod_two_pow x 8 i]
      simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      change ((x / 2^8).testBit i).toNat = _
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem wt_eq_hammingNorm (m x : ℕ) (hx : x < 256^m) :
    wt x = hammingNorm (fun i : Fin (8*m) => (x.testBit i.val).toNat) := by
  rw [wt_eq_sum m x hx, ← Fin.sum_univ_eq_sum_range]
  simp only [hammingNorm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have bit (b : Bool) : b.toNat = (if b.toNat ≠ 0 then 1 else 0) := by cases b <;> rfl
  exact bit _
/-- In a two-plane encoding, a coordinate is occupied when either bit is set. -/
theorem planes_eq_hammingNorm (m a b : ℕ) (h : a ||| b < 256^m) :
    wt (a ||| b) = hammingNorm (fun i : Fin (8*m) =>
      ((a.testBit i.val).toNat, (b.testBit i.val).toNat)) := by
  rw [wt_eq_hammingNorm m _ h]
  unfold hammingNorm
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or]
  have bits (s t : Bool) : (s || t).toNat ≠ 0 ↔ (s.toNat, t.toNat) ≠ (0 : ℕ × ℕ) := by
    cases s <;> cases t <;> decide
  exact bits _ _
end PackedWeight
