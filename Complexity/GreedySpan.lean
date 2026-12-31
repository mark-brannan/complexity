import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Greedy spanning by images of linear maps

A family of linear maps `B i : V → W` *gains at rate `c` above share `τ`* if every subspace `F`
of `W` that misses more than a share `τ` of the dimensions of `W` grows, when the image of some
`B i` is added to it, by at least `c` times the share it misses times `dim V`.

Each greedy step then multiplies the missing dimensions by at most `1 - c dim V / dim W`, which
is at most `exp (-(c dim V / dim W))`. So after `⌈log (1 / τ) dim W / (c dim V)⌉` steps the
images of the chosen maps span all but a share `τ` of `W`.

This is the greedy covering bound of L. A. Wolsey, *An analysis of the greedy algorithm for the
submodular set covering problem*, Combinatorica 2 (1982), 385–393, with the gain at each step
assumed rather than derived from submodularity and a best cover. Tau Ceti proves a form of it
with fixed constants, for a family that spreads
(`TauCeti.IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range`, in
`TauCeti/LinearAlgebra/Spreading.lean`); the statement here names the share `τ` and the rate
`c` instead.

Throughout, `dim` is `Module.finrank`, which is `0` on an infinite-dimensional space.

The theorem is stated and not yet proved.
-/

open Module Submodule LinearMap Finset

namespace Complexity

variable {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The family `B` *gains at rate `c` above share `τ`*: every subspace `F` of `W` that misses
more than a share `τ` of the dimensions of `W` grows, when the image of some `B i` is added, by
at least `c` times the share it misses times `dim V`. -/
def HasGreedyGain (B : ι → V →ₗ[K] W) (τ c : ℝ) : Prop :=
  ∀ F : Submodule K W, τ * finrank K W < (finrank K W - finrank K F : ℝ) →
    ∃ i : ι, c * ((finrank K W - finrank K F) / finrank K W) * finrank K V ≤
      (finrank K ↥(F ⊔ range (B i)) - finrank K F : ℝ)

/-- **Greedy spanning.** If the maps `B i : V → W` gain at rate `c > 0` above share `τ > 0`, and
`V` is finite-dimensional and nonzero, then the images of at most
`⌈log (1 / τ) dim W / (c dim V)⌉` of them together span all but a share `τ` of the dimensions
of `W`. -/
theorem HasGreedyGain.exists_card_le_and_codim_le {B : ι → V →ₗ[K] W} {τ c : ℝ}
    (hB : HasGreedyGain B τ c) (hτ : 0 < τ) (hc : 0 < c) (hV : 0 < finrank K V) :
    ∃ t : Finset ι,
      #t ≤ ⌈Real.log τ⁻¹ * finrank K W / (c * finrank K V)⌉₊ ∧
      (finrank K W - finrank K ↥(⨆ i ∈ t, range (B i)) : ℝ) ≤ τ * finrank K W := by
  sorry

end Complexity
