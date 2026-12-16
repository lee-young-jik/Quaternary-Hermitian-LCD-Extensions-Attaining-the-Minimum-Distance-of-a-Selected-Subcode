import Checks.Core

namespace TableChecks

/-- Entanglement count and distance comparison against the cited entries.
The construction of an EAQECC from an LCD generator is a separate theorem. -/
theorem table3_comparisons :
    ([(35,5,22,30,21,1),
      (42,8,25,34,20,5),
      (44,5,30,39,29,1),
      (45,7,27,38,26,1),
      (45,8,27,37,25,2),
      (49,7,29,42,28,1),
      (50,5,34,45,25,9),
      (54,9,28,45,27,1),
      (63,6,42,57,40,2),
      (63,7,41,56,38,3),
      (63,8,40,55,36,4)] :
      List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).all
      (fun (n,k,d,c,prior,gain) => c == n-k && 0 < gain && d == prior+gain) = true := by decide

end TableChecks
