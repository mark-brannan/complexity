/-!
# Gate elimination: the local facts, checked by enumeration

The 3n − o(n) lower bound of Demenkov and Kulikov for affine dispersers (ECCC
TR11-026) is a gate-elimination argument. Each step picks the first gate `P`, in
topological order, that is not an XOR gate of out-degree one, applies one
substitution, and counts the gates and inputs that leave the circuit. The measure
is gates plus inputs still in use, and each step must cut it by at least 4.

This file checks, over every two-input gate, the local Boolean facts each case
of that step rests on, by `decide`. It does not model circuits with fan-out:
which gates are distinct, and that a gate made constant is not the output, are
stated in prose below and are not checked here. The XOR-tree lemma is proved in
`Complexity/XorTree.lean`, for a tree taken alone.
-/

namespace Complexity.GateElimination

/-- A two-input Boolean gate, as its truth table: `f ab` is its value on
inputs `a`, `b`. -/
structure Gate where
  f00 : Bool
  f01 : Bool
  f10 : Bool
  f11 : Bool
  deriving DecidableEq, Repr

namespace Gate

/-- The value of gate `g` on inputs `a` and `b`. -/
def ap (g : Gate) : Bool → Bool → Bool
  | false, false => g.f00
  | false, true => g.f01
  | true, false => g.f10
  | true, true => g.f11

/-- All 16 two-input gates. -/
def all : List Gate :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => ⟨a, b, c, d⟩

/-- Every gate is in `all`, so a fact checked over `all` holds of every gate. -/
theorem mem_all : ∀ g : Gate, g ∈ all := by
  intro ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The gate's value depends on its first input. -/
def usesLeft (g : Gate) : Bool := g.ap false false != g.ap true false || g.ap false true != g.ap true true

/-- The gate's value depends on its second input. -/
def usesRight (g : Gate) : Bool := g.ap false false != g.ap false true || g.ap true false != g.ap true true

/-- Degenerate: constant, or a copy or negation of one input. -/
def degenerate (g : Gate) : Bool := !(g.usesLeft && g.usesRight)

/-- XOR-type: `a ⊕ b` or its negation. -/
def xorType (g : Gate) : Bool := g.f00 == g.f11 && g.f01 == g.f10 && g.f00 != g.f01

/-- AND-type: neither degenerate nor XOR-type. -/
def andType (g : Gate) : Bool := !g.degenerate && !g.xorType

end Gate

open Gate

/-- The 16 gates split 6 degenerate, 8 AND-type, 2 XOR-type. -/
theorem gate_kinds_count :
    Gate.all.length = 16 ∧ (Gate.all.filter degenerate).length = 6 ∧
    (Gate.all.filter andType).length = 8 ∧ (Gate.all.filter xorType).length = 2 := by
  decide

/-- The AND-type gates are exactly `((a ⊕ p) ∧ (b ⊕ q)) ⊕ r`. -/
theorem andType_iff_form :
    ∀ g ∈ Gate.all, g.andType = true ↔
      ∃ p q r : Bool, ∀ a b : Bool, g.ap a b = (((a ^^ p) && (b ^^ q)) ^^ r) := by
  decide

/-- Every AND-type gate has, at each input, a value that makes it constant.
Cases 2.1, 2.2 and 2.3 fix that input to that value. -/
theorem andType_killable :
    ∀ g ∈ Gate.all, g.andType = true →
      (∃ c : Bool, ∀ b, g.ap c b = g.ap c false) ∧
      (∃ c : Bool, ∀ a, g.ap a c = g.ap false c) := by
  decide

/-- No constant at either input makes an XOR-type gate constant. So case 1 needs
an affine substitution, not a constant. -/
theorem xorType_not_killable :
    ∀ g ∈ Gate.all, g.xorType = true →
      (∀ c : Bool, g.ap c false ≠ g.ap c true) ∧ (∀ c : Bool, g.ap false c ≠ g.ap true c) := by
  decide

/-- A gate with one constant input is degenerate in its other: constant, a copy or
a negation. So every successor of a gate made constant, and every other gate fed
by a fixed input, leaves the circuit. -/
theorem constant_input_degenerate :
    ∀ g ∈ Gate.all, ∀ c : Bool,
      ((∀ b, g.ap c b = g.ap c false) ∨ (∀ b, g.ap c b = b) ∨ (∀ b, g.ap c b = !b)) ∧
      ((∀ a, g.ap a c = g.ap false c) ∨ (∀ a, g.ap a c = a) ∨ (∀ a, g.ap a c = !a)) := by
  decide

/-- Case 2.2.2 as a pattern: `P` is AND-type on `xi`, `xj`; its only successor `Q`
is fed by `P` and by `xi`, in either slot, and is any gate. One value of `xi`
makes both `P` and `Q` constant in `xj`. -/
theorem case_2_2_2 :
    ∀ p ∈ Gate.all, p.andType = true → ∀ q ∈ Gate.all, ∀ slot : Bool,
      ∃ c : Bool, (∀ xj, p.ap c xj = p.ap c false) ∧
        ∀ xj, (if slot then q.ap (p.ap c xj) c else q.ap c (p.ap c xj)) =
          (if slot then q.ap (p.ap c false) c else q.ap c (p.ap c false)) := by
  decide

/-- The six leaf cases of one elimination step. -/
inductive Leaf
  /-- `P` is XOR-type and feeds two or more gates. -/
  | xorShared
  /-- `P` is AND-type and one of its inputs is a gate `Q` (an XOR of inputs). -/
  | andOverGate
  /-- `P` is AND-type on inputs `xi`, `xj`; `xi` feeds two or more gates; `P`
  feeds two or more gates. The paper settles it in a sentence and gives it no
  number. -/
  | andSharedShared
  /-- As above, but `P` feeds one gate `Q`, and `xi` does not feed `Q`. -/
  | andSharedOther
  /-- As above, but `xi` also feeds `Q`. -/
  | andSharedSame
  /-- `P` is AND-type on inputs `xi`, `xj`, each feeding only `P`. -/
  | andPrivate
  deriving DecidableEq, Repr

namespace Leaf

/-- Every leaf. -/
def all : List Leaf :=
  [xorShared, andOverGate, andSharedShared, andSharedOther, andSharedSame, andPrivate]

/-- Gates that leave the circuit, as counted in the paper. -/
def gatesRemoved : Leaf → Nat
  | xorShared => 3        -- P and two successors
  | andOverGate => 3      -- Q, P and a successor of P
  | andSharedShared => 3  -- P and two successors
  | andSharedOther => 3   -- P, Q and xi's other gate
  | andSharedSame => 3    -- P, Q and a successor of Q
  | andPrivate => 2       -- P and a successor

/-- Inputs that leave the circuit. -/
def inputsRemoved : Leaf → Nat
  | andPrivate => 2       -- xi, and xj, which fed only P
  | _ => 1

end Leaf

/-- Each leaf cuts gates plus inputs by at least 4, the count the 3n − d bound
needs. This checks the arithmetic only: that the counted gates are distinct and
do leave the circuit rests on the facts above and on the prose of the paper. -/
theorem leaf_cut : ∀ l : Leaf, 4 ≤ l.gatesRemoved + l.inputsRemoved := by
  intro l; cases l <;> decide

end Complexity.GateElimination
