import Complexity.GreedySpan
import Mathlib.Data.Fintype.BigOperators
import Complexity.GateElimination
import Complexity.XorTree

namespace Complexity

/-- There are `2 ^ 2 ^ n` Boolean functions of `n` inputs. -/
theorem card_boolean_functions (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
  simp

end Complexity
