import Profile
import Quantum

/-! General proofs in manuscript order. Finite data checks are separate. -/
open HermitianLCD

-- Theorems 3.1 and 3.2
#print axioms suffix_rank
#print axioms rank_extension_iff
#print axioms adapted_coordinates
#print axioms prescribed_rank_length
#print axioms maximizing_parent_extension
-- Corollary 3.3
#print axioms auxiliary_blocks
#print axioms auxiliary_extension
-- Proposition 3.4 and Theorem 3.5
#print axioms column_selection_iff
#print axioms rank_three_length_bound
-- Theorem 3.6
#print axioms exact_distance
#print axioms unrestricted_target_iff
#print axioms best_at_length
#print axioms shortest_length
-- Section 4
#print axioms zero_padding
#print axioms lcd_to_eaqecc

-- Necessary conditions for an LCD extension of larger distance
#print axioms hull_kernel_trivial
#print axioms minimum_word_must_gain
