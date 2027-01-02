# Symbols

What each mathematical symbol is called, and the English for it. **"Put in its
place"** is wording you can drop into the sentence where the symbol stood.
**"Lean"** is what to type in the editor, then space.

A pull request that brings in a new symbol, or uses one in a new sense, adds or
revises its row here. Class names (NP, BPP, ACC⁰) are not symbols and don't go
here.

## Whole lines, read aloud

| Written | Read |
| -- | -- |
| `∀ x, x ∈ L ↔ f x ∈ L'` | For every x: x is in L exactly when f of x is in L′. |
| P ⊆ NP ∩ coNP | Everything in P is also in both NP and coNP. |
| NEXP ⊄ ACC⁰ | Something in NEXP is not in ACC⁰. |
| DTIME(n) ⊊ NTIME(n) | Everything in DTIME(n) is in NTIME(n), and NTIME(n) has more besides. |
| If ETH is false, then for every ε > 0, 3SAT is in time 2^(εn) | If the exponential time hypothesis fails, 3SAT runs in about 2^(εn) steps for any ε > 0, however small. |
| `¬∃ n : ℕ, m = 2 * n` | There is no natural number n for which m is 2n. So m is not even. |
| `fun n ↦ 2 ^ n` | The function that takes n to 2 to the n. |

## Logic

| Symbol | Name | Put in its place | Lean |
| -- | -- | -- | -- |
| ∀ | universal quantifier | for every | `\all` |
| ∃ | existential quantifier | there is at least one … such that | `\ex` |
| ¬ | negation | it is not the case that | `\not` |
| ∧ | conjunction | and | `\and` |
| ∨ | disjunction | or (one, the other, or both) | `\or` |
| → | implication; also function arrow, limit | *between statements:* if … then …; *between types:* takes a … and gives a …; *in a limit:* approaches | `\r` |
| ← | left arrow | *in a Lean `do` block:* gets its value from; *in `rw`:* use the equation right to left | `\l` |
| ⊕, `^^` | exclusive or, XOR | *on two bits:* one or the other but not both; `a ^^ b` is Lean's XOR of two `Bool`s | `\oplus`; `^^` is typed as is |
| `&&`, `\|\|`, `!`, `==`, `!=` | Boolean and, or, not, equal, not-equal | *on `Bool` values, computed rather than stated:* and, or, not, is the same as, differs from | typed as is |
| ⟨ … ⟩ | anonymous constructor | *in Lean:* the value built from these parts, in the order its fields are declared | `\<` … `\>` |
| ↥ | coercion to a type | *in Lean, before a subspace:* the elements of; can be read as nothing | `\u-\|` |
| ↔ | biconditional, "iff" | exactly when | `\iff` |
| ⊢ | turnstile | *in Lean's goal view:* still to prove; *in logic:* proves | `\goal` |
| · | centre dot | *in `(· * 10)`:* the slot the argument fills; *opening a tactic line:* now for this goal | `\.` |
| `<;>` | tactic sequencing on all goals | *between two tactics:* then, on every goal the first one leaves, | typed as is |
| `?_` | placeholder goal | *in `refine`:* this part is proved afterwards, as a goal of its own | typed as is |

## Sets and classes

| Symbol | Name | Put in its place | Lean |
| -- | -- | -- | -- |
| ∈ | element of | is in | `\in` |
| ∉ | not an element of | is not in | `\notin` |
| ⊆ | subset | is contained in (and may be equal to) | `\sub` |
| ⊂ | subset, *ambiguous* | see the traps below | `\ssub` |
| ⊊ | proper subset | is contained in, and smaller than | `\subsetneq` |
| ⊄ | not a subset | is not contained in | `\nsubset` |
| ∩ | intersection | and also in; "both A and B" | `\cap` |
| ∪ | union | or in; "A or B or both" | `\cup` |
| ⋃ | indexed union | in at least one of | `\U` |
| ∅ | empty set | the set with nothing in it | `\empty` |
| ⊔ | join, supremum | *between subspaces:* the span of both; *between numbers:* the larger of | `\sup` |
| ⨆ i ∈ t | indexed join, indexed supremum | *of subspaces:* the span of all the … for i in t | `\supr` |

## Kinds of number

| Symbol | Name | Put in its place | Lean |
| -- | -- | -- | -- |
| ℕ | naturals | the whole numbers 0, 1, 2, … | `\N` |
| ℤ | integers | the whole numbers, negatives included | `\Z` |
| ℝ | reals | the real numbers, every point on the line | `\R` |
| ℝ≥0∞ | extended nonnegative reals | the real numbers from 0 up, with infinity | `\ennreal` |
| ℂ | complexes | the complex numbers, every point in the plane | `\C` |
| ∞ | infinity | without end | `\infty` |

`n : ℕ` reads "n is a natural number".

## Comparing and calculating

| Symbol | Name | Put in its place | Lean |
| -- | -- | -- | -- |
| ≠ | not equal | is different from | `\ne` |
| ≤ , ≥ | at most, at least | is at most , is at least | `\le` , `\ge` |
| ≤ₚ | polynomial-time reducibility | is no harder than, up to a polynomial-time translation | `\le` then `\_p` |
| ≈ | approximately equal | is about | `\approx` |
| × | multiplication sign; also product type | *between numbers:* times; *between types:* a pair of a … and a … | `\x` |
| →ₗ[K] | linear map | *between vector spaces over K:* a linear map from … to … | `\r` then `\_l` |
| − | minus sign | minus | plain `-` |
| √ | square root | the square root of | `\sqrt` |
| ⌊x⌋ | floor | x rounded down | `\clL` , `\clR` |
| ⌊x⌋₊ | natural-number floor | x rounded down, or 0 if x is negative | then `\_+` |
| ⌈x⌉₊ | natural-number ceiling | x rounded up, or 0 if x is negative | `\lceil` , `\rceil` then `\_+` |
| x⁻¹ | inverse | one over x; in Lean `0⁻¹` is 0 | `\inv` |
| `#t` | cardinality of a finite set | the number of things in t | plain `#` |
| ∑ (or Σ) | summation | the sum of … over … | `\sum` |
| ∫ | integral | the integral of; "the area under" when values are ≥ 0 | `\integral` |
| ↦ | maps to | is sent to | `\mapsto` |
| 𝓝 a | neighbourhood filter | the points near a | `\nhds` |
| 𝓝[≠] a | punctured neighbourhood | the points near a, but not a itself | `\nhds[\ne]` |
| ⊤ | top | the largest possible value, often "infinite" | `\top` |
| ⊥ | bottom | the smallest possible value; *of subspaces:* the zero subspace | `\bot` |
| ▷ | left-end marker | the mark at the start of a Turing machine's tape | `\rhd` |

Raised and lowered marks: xⁿ or `x ^ n` is "x to the n". A low number on a variable, as in
x₂, is usually only a label; in log₂ it is the base, and in Σ₂ or Π₂ it counts the alternating
quantifier blocks. The ⁰ in AC⁰ is part of the name: "A C zero".

## Growth rates

These are letters, but they work as phrases about size, for large n and
ignoring constant factors.

| Written | Name | Put in its place |
| -- | -- | -- |
| O(f) | big O | grows no faster than f |
| o(f) | little o | grows strictly slower than f |
| Ω(f) | big omega | grows at least as fast as f |
| ω(f) | little omega | grows strictly faster than f |
| Θ(f) | big theta | grows at the same rate as f |

So 2^o(n) is **sub-exponential**: the exponent itself grows slower than n.
`f =O[atTop] g` in Lean is "f is O(g)" for large n (`atTop`); that `=` is not equality.

## Greek letters

A Greek letter is a name, like x. It means what the page says it means. These
are common uses, not fixed ones.

| Letter | Say | Often stands for | Lean |
| -- | -- | -- | -- |
| γ | gamma | Euler's constant, about 0.577 | `\g` |
| Γ | capital gamma | a Turing machine's tape alphabet | `\G` |
| δ | delta | a small positive number, as in 2^(δn); a Turing machine's rule for its next move | `\de` |
| ε | epsilon | a positive number, as small as you like | `\e` |
| ζ | zeta | the Riemann zeta function | `\ze` |
| ι | iota | an index type: the set of names that something, such as a circuit's inputs or the maps B i, is labelled by | `\iota` |
| Λ | capital lambda | the von Mangoldt function: log p at a power of a prime p, otherwise 0 | `\L` |
| π | pi | 3.14159… | `\pi` |
| Π | capital pi | in Π₂, a statement shaped "for every … there is …" | `\P` |
| ρ | rho | a zero of the zeta function | `\rh` |
| τ | tau | a threshold share, as in "all but a share τ" | `\tau` |
| Σ | capital sigma | a sum; in Σ₂, "there is … such that for every …"; in Σ*, all strings over the alphabet Σ | `\S` |
| φ | phi | a logical formula, as in "is φ satisfiable?" | `\ph` |
| Φ | capital phi | a function, or a formula | `\GF` |
| χ | chi | a Dirichlet character, a repeating multiplicative function on the integers | `\chi` |

## Traps

- **⊂ has two meanings.** Some authors mean "contained in, maybe equal"; others
  mean "strictly smaller". Lean's Mathlib means strictly smaller. ⊆ and ⊊ say
  which one is meant.
- **⊄ is not "strictly bigger" and not "nothing in common".** It says only that
  at least one thing is missing.
- **∈ or ⊆?** A problem is *in* a class (SAT ∈ NP). A class is *contained in* a
  class (P ⊆ NP).
- **Order matters.** "∀ x ∃ y": each x gets its own y. "∃ y ∀ x": one y serves
  every x. Everybody has a mother; nobody is everybody's mother.
- **→ promises nothing when the first part is false.** "If 1 = 2 then P = NP"
  is true.
- **∑ and Σ look alike and are different characters.** Lean's sum is `\sum`.
