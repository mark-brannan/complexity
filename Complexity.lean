import Mathlib.Data.Fintype.BigOperators

namespace Complexity

/-- There are `2 ^ 2 ^ n` Boolean functions of `n` inputs. -/
theorem card_boolean_functions (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
  simp  -- temporary: exercises the Refuto job; reverted before merge

end Complexity
