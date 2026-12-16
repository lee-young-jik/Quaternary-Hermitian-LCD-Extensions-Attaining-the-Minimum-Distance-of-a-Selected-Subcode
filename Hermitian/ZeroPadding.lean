import Hermitian.Hull

/-! Section 4. Zero padding preserves the LCD property and distance. -/

namespace HermitianLCD
open Matrix
variable {K I J S : Type} [Field K] [StarRing K] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] in
theorem zero_padding (G : Matrix I J K) (full : G.rank = Fintype.card I) :
    let E := Matrix.fromCols G (0 : Matrix I S K)
    E.rank = Fintype.card I ∧ messageHull E = messageHull G ∧
    ∀ u, wordWeight (E.vecMul u) = wordWeight (G.vecMul u) := by
  refine ⟨(extension_parameters_rank G _ full).2,?_,?_⟩
  · ext u
    change (((Matrix.fromCols G (0 : Matrix I S K)) * _).vecMul u = 0) ↔ _
    simp [appended_gram,messageHull]
  · intro u
    rw [appended_weight]
    simp [wordWeight]

end HermitianLCD
