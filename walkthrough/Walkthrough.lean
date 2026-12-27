/-
  Lean 4 walkthrough. Work top to bottom.
  Ctrl+Shift+Enter opens the Infoview: it shows what Lean knows at your cursor.
-/

-- 1. Lean runs code. Put the cursor on a line and read the Infoview.
#eval 2 + 3
#eval [1, 2, 3].map (· * 10)

-- 2. Everything has a type. A statement is a type, and a proof is a value of it.
#check 2 + 3              -- a number
#check 2 + 3 = 5          -- a statement (`Prop`)
example : 2 + 3 = 5 := rfl  -- a proof of that statement

-- 3. Functions by pattern matching.
def double : Nat → Nat
  | 0     => 0
  | n + 1 => double n + 2

#eval double 21

-- 4. The simplest proof. `rfl`: both sides compute to the same thing.
theorem double_three : double 3 = 6 := rfl

-- 5. A tactic proof. Click at the end of each line and watch the goal change.
theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>       -- `ih` is the induction hypothesis
    simp only [double] -- unfold one step of `double`
    omega              -- finish the arithmetic

-- 6. Your turn. Replace each `sorry` (a hole, marked with a warning).
theorem ex1 : double 10 = 20 := by
  sorry  -- temporary: exercises the Refuto job; reverted before merge

theorem ex2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sorry  -- try `constructor`, then look at the two goals

theorem ex3 (n : Nat) : 2 * n + 2 = double (n + 1) := by
  sorry  -- `double_eq` above is useful: try `rw [double_eq]`

-- 7. A first step toward the real subject: Boolean circuits.
inductive Circuit where
  | input (i : Nat)
  | not (c : Circuit)
  | and (a b : Circuit)
  | or (a b : Circuit)

def Circuit.eval (x : Nat → Bool) : Circuit → Bool
  | .input i => x i
  | .not c   => !(c.eval x)
  | .and a b => a.eval x && b.eval x
  | .or a b  => a.eval x || b.eval x

/-- Number of gates; inputs are free. -/
def Circuit.gates : Circuit → Nat
  | .input _ => 0
  | .not c   => c.gates + 1
  | .and a b => a.gates + b.gates + 1
  | .or a b  => a.gates + b.gates + 1

def xorCircuit : Circuit :=
  .and (.or (.input 0) (.input 1)) (.not (.and (.input 0) (.input 1)))

#eval xorCircuit.gates

-- An upper bound: XOR needs at most this many gates, on every input.
theorem xorCircuit_correct (x : Nat → Bool) :
    xorCircuit.eval x = (x 0 != x 1) := by
  simp only [xorCircuit, Circuit.eval]
  cases x 0 <;> cases x 1 <;> rfl

-- A lower bound says NO smaller circuit works. That is the hard direction.
