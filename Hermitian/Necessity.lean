import Hermitian.Hull

/-! Necessary conditions on the kernel of the appended block.
These arguments work for arbitrary rank. -/

namespace HermitianLCD
open Matrix
variable {K I J S : Type} [Field K] [StarRing K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype S]

omit [DecidableEq K] in
/-- A hull message killed by the appended block remains a hull message.
Thus an LCD extension must separate every nonzero hull message. -/
theorem hull_kernel_trivial (G : Matrix I J K) (A : Matrix I S K)
    (lcd : messageHull (Matrix.fromCols G A) = ⊥)
    (u : I → K) (hu : u ∈ messageHull G) (hz : A.vecMul u = 0) : u = 0 := by
  change (G * G.conjTranspose).vecMul u = 0 at hu
  have mem : u ∈ messageHull (Matrix.fromCols G A) := by
    change ((Matrix.fromCols G A) * (Matrix.fromCols G A).conjTranspose).vecMul u = 0
    rw [appended_gram, Matrix.vecMul_add, hu, ← Matrix.vecMul_vecMul, hz]
    simp
  simpa only [lcd, Submodule.mem_bot] using mem

omit [StarRing K] in
/-- The minimum-weight messages all need a nonzero suffix for a strict gain. -/
theorem minimum_word_must_gain (G : Matrix I J K) (A : Matrix I S K)
    (d : ℕ) (gain : ∀ u : I → K, u ≠ 0 → d < wordWeight ((Matrix.fromCols G A).vecMul u))
    (u : I → K) (hu : u ≠ 0) (light : wordWeight (G.vecMul u) = d) :
    A.vecMul u ≠ 0 := by
  intro hz
  have h := gain u hu
  rw [appended_weight, light, hz] at h
  simp [wordWeight] at h

end HermitianLCD
