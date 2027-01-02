/-!
# Gate elimination: the XOR-tree lemma

The gate-elimination step of Demenkov and Kulikov (ECCC TR11-026) substitutes
an XOR of inputs for one input, so that a chosen XOR gate becomes constant. The
gates under that gate form a tree when each of them feeds exactly one gate. This
file proves the one part of the step that is general in the number of inputs:
the expression substituted for the input is computed by a fresh tree with
strictly fewer gates than the tree it makes constant, and the fresh tree does
not read the input it replaces.

The tree is modelled alone. There is no circuit with fan-out here, so the file
does not say what the substitution does to the rest of a circuit.
-/

namespace Complexity.GateElimination

/-- A tree of XOR-type gates over inputs named by `ι`. `leaf j` is the input
`j`; `node c l r` is one gate, computing `l ⊕ r ⊕ c`, so `c` tells XOR from
XNOR. Being a tree, each gate but the root feeds exactly one gate. One input
may sit at several leaves. -/
inductive XorTree (ι : Type) where
  | leaf : ι → XorTree ι
  | node : Bool → XorTree ι → XorTree ι → XorTree ι

namespace XorTree

variable {ι : Type}

/-- The value of the tree under the assignment `x`. -/
def eval (x : ι → Bool) : XorTree ι → Bool
  | leaf j => x j
  | node c l r => (eval x l ^^ eval x r) ^^ c

/-- The number of gates in the tree. -/
def gates : XorTree ι → Nat
  | leaf _ => 0
  | node _ l r => gates l + gates r + 1

/-- The value of an optional tree; no tree counts as `false`. -/
def evalOpt (x : ι → Bool) : Option (XorTree ι) → Bool
  | none => false
  | some t => eval x t

variable [DecidableEq ι]

/-- The assignment `x` with input `i` set to `b`. -/
def setInput (x : ι → Bool) (i : ι) (b : Bool) : ι → Bool :=
  fun j => if j = i then b else x j

/-- The number of leaves of the tree that are the input `i`. -/
def occ (i : ι) : XorTree ι → Nat
  | leaf j => if j = i then 1 else 0
  | node _ l r => occ i l + occ i r

/-- Whether the input `i` sits at an odd number of leaves. `eval_setInput`
shows this is exactly when the tree's value depends on `i`. -/
def odd (i : ι) : XorTree ι → Bool
  | leaf j => decide (j = i)
  | node _ l r => odd i l ^^ odd i r

/-- The tree with every leaf `i` cut out, or `none` when every leaf is `i`. A
gate that loses one side is removed and its other side takes its place. -/
def strip (i : ι) : XorTree ι → Option (XorTree ι)
  | leaf j => if j = i then none else some (leaf j)
  | node c l r =>
    match strip i l, strip i r with
    | none, none => none
    | some l', none => some l'
    | none, some r' => some r'
    | some l', some r' => some (node c l' r')

/-- The XOR of the constants of the gates that `strip i` removes. -/
def lost (i : ι) : XorTree ι → Bool
  | leaf _ => false
  | node c l r =>
    match strip i l, strip i r with
    | some _, some _ => lost i l ^^ lost i r
    | _, _ => (lost i l ^^ lost i r) ^^ c

/-- Setting the input `i` to `b` instead of `false` flips the tree's value
exactly when `b` is `true` and `i` sits at an odd number of leaves. -/
theorem eval_setInput (x : ι → Bool) (i : ι) (b : Bool) (t : XorTree ι) :
    eval (setInput x i b) t = (eval (setInput x i false) t ^^ (b && odd i t)) := by
  induction t with
  | leaf j =>
    by_cases h : j = i <;> simp [eval, setInput, odd, h]
  | node c l r ihl ihr =>
    simp only [eval, odd, ihl, ihr]
    cases eval (setInput x i false) l <;> cases eval (setInput x i false) r <;>
      cases odd i l <;> cases odd i r <;> cases b <;> cases c <;> rfl

/-- A tree with no leaf `i` does not read the input `i`. -/
theorem eval_setInput_of_occ_eq_zero (x : ι → Bool) (i : ι) (b : Bool)
    (t : XorTree ι) (h : occ i t = 0) : eval (setInput x i b) t = eval x t := by
  induction t with
  | leaf j =>
    by_cases hj : j = i
    · simp [occ, hj] at h
    · simp [eval, setInput, hj]
  | node c l r ihl ihr =>
    simp only [occ] at h
    simp only [eval, ihl (by omega), ihr (by omega)]

/-- What `strip i` leaves: nothing when every leaf is `i`; otherwise a tree
with no leaf `i` and one gate fewer for each leaf `i` cut out. -/
theorem strip_spec (i : ι) (t : XorTree ι) :
    match strip i t with
    | none => occ i t = gates t + 1
    | some t' => occ i t' = 0 ∧ gates t' + occ i t = gates t := by
  induction t with
  | leaf j =>
    by_cases h : j = i <;> simp [strip, occ, gates, h]
  | node c l r ihl ihr =>
    simp only [strip, occ, gates]
    cases hl : strip i l <;> cases hr : strip i r <;>
      simp only [hl, hr, occ, gates] at ihl ihr ⊢ <;> omega

/-- With the input `i` at `false`, the tree's value is the value of what
`strip i` leaves, XORed with the constant `lost i`. -/
theorem eval_eq_strip (x : ι → Bool) (i : ι) (hx : x i = false) (t : XorTree ι) :
    eval x t = (evalOpt x (strip i t) ^^ lost i t) := by
  induction t with
  | leaf j =>
    by_cases h : j = i <;> simp [eval, evalOpt, strip, lost, h, hx]
  | node c l r ihl ihr =>
    simp only [eval, strip, lost, ihl, ihr]
    cases strip i l <;> cases strip i r <;> simp only [evalOpt, eval] <;>
      cases lost i l <;> cases lost i r <;> cases c <;> simp

/-- **The XOR-tree lemma.** Let `t` be a tree of XOR gates whose value depends
on the input `i`, and `c` a target constant. Then `t` is made constantly `c`
either by setting `i` to a constant, or by substituting for `i` the value of a
fresh tree `t'`, XORed with a constant `b`. The fresh tree does not read `i`
and has strictly fewer gates than `t`. -/
theorem exists_substitute (t : XorTree ι) (i : ι) (hodd : odd i t = true) (c : Bool) :
    (∃ b : Bool, ∀ x : ι → Bool, eval (setInput x i b) t = c) ∨
    ∃ (t' : XorTree ι) (b : Bool), occ i t' = 0 ∧ gates t' + 1 ≤ gates t ∧
      ∀ x : ι → Bool, eval (setInput x i (eval x t' ^^ b)) t = c := by
  have hspec := strip_spec i t
  have hev : ∀ x : ι → Bool, eval (setInput x i false) t =
      (evalOpt (setInput x i false) (strip i t) ^^ lost i t) :=
    fun x => eval_eq_strip _ i (by simp [setInput]) t
  cases hs : strip i t with
  | none =>
    refine Or.inl ⟨lost i t ^^ c, fun x => ?_⟩
    rw [eval_setInput, hev, hs, hodd]
    cases lost i t <;> cases c <;> rfl
  | some t' =>
    rw [hs] at hspec
    have hocc : 1 ≤ occ i t := by
      cases h : occ i t with
      | zero =>
        have := eval_setInput (fun _ => false) i true t
        rw [eval_setInput_of_occ_eq_zero _ i true t h,
          eval_setInput_of_occ_eq_zero _ i false t h, hodd] at this
        cases h' : eval (fun _ => false) t <;> simp [h'] at this
      | succ n => omega
    refine Or.inr ⟨t', lost i t ^^ c, hspec.1, by omega, fun x => ?_⟩
    rw [eval_setInput, hev, hs, hodd]
    simp only [evalOpt, eval_setInput_of_occ_eq_zero _ i false t' hspec.1]
    cases eval x t' <;> cases lost i t <;> cases c <;> rfl

/-- An instance: `x₀ ⊕ x₁ ⊕ x₂ ⊕ 1` as two gates. Cutting out `x₀` leaves one
gate over `x₁` and `x₂`, and the input `x₀` sits at one leaf. -/
example :
    let t : XorTree (Fin 3) := node true (node false (leaf 0) (leaf 1)) (leaf 2)
    (strip 0 t).map gates = some 1 ∧ gates t = 2 ∧ odd 0 t = true ∧ lost 0 t = false := by
  decide

end XorTree

end Complexity.GateElimination
