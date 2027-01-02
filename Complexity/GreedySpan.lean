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

The proof runs the greedy steps one at a time: `HasGreedyGain.exists_step` takes one, and
`HasGreedyGain.exists_card_le_and_codim_le_max` bounds what is missing after `l` of them.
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

/-- One greedy step: a subspace that misses more than a share `τ` of `W` can be grown, by the
image of one map, to miss at most `1 - c dim V / dim W` times as much. -/
theorem HasGreedyGain.exists_step {B : ι → V →ₗ[K] W} {τ c : ℝ} (hB : HasGreedyGain B τ c)
    (F : Submodule K W) (hF : τ * finrank K W < (finrank K W - finrank K F : ℝ))
    (hW : 0 < finrank K W) :
    ∃ i : ι, (finrank K W - finrank K ↥(F ⊔ range (B i)) : ℝ) ≤
      (1 - c * finrank K V / finrank K W) * (finrank K W - finrank K F) := by
  obtain ⟨i, hi⟩ := hB F hF
  refine ⟨i, ?_⟩
  have hn : (finrank K W : ℝ) ≠ 0 := by positivity
  have key : (1 - c * finrank K V / finrank K W) * (finrank K W - finrank K F : ℝ) =
      (finrank K W - finrank K F) - c * ((finrank K W - finrank K F) / finrank K W) *
        finrank K V := by
    field_simp
  rw [key]
  linarith

/-- After `l` greedy steps, at most `l` maps leave a missing share of at most the larger of `τ`
and `exp (-(l c dim V / dim W))`. -/
theorem HasGreedyGain.exists_card_le_and_codim_le_max {B : ι → V →ₗ[K] W} {τ c : ℝ}
    (hB : HasGreedyGain B τ c) (hτ : 0 < τ) (hW : 0 < finrank K W) (l : ℕ) :
    ∃ t : Finset ι, #t ≤ l ∧
      (finrank K W - finrank K ↥(⨆ i ∈ t, range (B i)) : ℝ) ≤
        max (τ * finrank K W) (Real.exp (-(c * finrank K V / finrank K W * l)) * finrank K W) := by
  classical
  set r : ℝ := c * finrank K V / finrank K W with hr
  induction l with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    have h0 : (⨆ i ∈ (∅ : Finset ι), range (B i)) = ⊥ := by simp
    rw [h0, finrank_bot]
    simp
  | succ l ih =>
    obtain ⟨t, ht, hm⟩ := ih
    set m : ℝ := (finrank K W - finrank K ↥(⨆ i ∈ t, range (B i)) : ℝ) with hm_def
    by_cases hlow : m ≤ τ * finrank K W
    · exact ⟨t, ht.trans (Nat.le_succ l), hlow.trans (le_max_left _ _)⟩
    · replace hlow := not_le.mp hlow
      have hm' : m ≤ Real.exp (-(r * l)) * finrank K W := by
        rcases le_max_iff.mp hm with h | h
        · exact absurd h (not_le.mpr hlow)
        · exact h
      have hm0 : 0 ≤ m := le_trans (by positivity) hlow.le
      obtain ⟨i, hi⟩ := hB.exists_step _ hlow hW
      refine ⟨insert i t, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht), ?_⟩
      rw [Finset.iSup_insert, sup_comm]
      refine le_trans hi (le_trans ?_ (le_max_right _ _))
      have hexp : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
      calc (1 - r) * m ≤ Real.exp (-r) * m := mul_le_mul_of_nonneg_right hexp hm0
        _ ≤ Real.exp (-r) * (Real.exp (-(r * l)) * finrank K W) :=
          mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le
        _ = Real.exp (-(r * ↑(l + 1))) * finrank K W := by
          rw [← mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf

/-- **Greedy spanning.** If the maps `B i : V → W` gain at rate `c > 0` above share `τ > 0`, and
`V` is finite-dimensional and nonzero, then the images of at most
`⌈log (1 / τ) dim W / (c dim V)⌉` of them together span all but a share `τ` of the dimensions
of `W`. -/
theorem HasGreedyGain.exists_card_le_and_codim_le {B : ι → V →ₗ[K] W} {τ c : ℝ}
    (hB : HasGreedyGain B τ c) (hτ : 0 < τ) (hc : 0 < c) (hV : 0 < finrank K V) :
    ∃ t : Finset ι,
      #t ≤ ⌈Real.log τ⁻¹ * finrank K W / (c * finrank K V)⌉₊ ∧
      (finrank K W - finrank K ↥(⨆ i ∈ t, range (B i)) : ℝ) ≤ τ * finrank K W := by
  classical
  rcases Nat.eq_zero_or_pos (finrank K W) with hW | hW
  · refine ⟨∅, by simp, ?_⟩
    simp [hW]
  set l : ℕ := ⌈Real.log τ⁻¹ * finrank K W / (c * finrank K V)⌉₊ with hl
  obtain ⟨t, ht, hm⟩ := hB.exists_card_le_and_codim_le_max hτ hW l
  refine ⟨t, ht, hm.trans (max_le le_rfl ?_)⟩
  have hn : (0 : ℝ) < finrank K W := by exact_mod_cast hW
  have hd : (0 : ℝ) < finrank K V := by exact_mod_cast hV
  have hr : 0 < c * finrank K V / finrank K W := by positivity
  have hceil : Real.log τ⁻¹ * finrank K W / (c * finrank K V) ≤ l := Nat.le_ceil _
  have hlog : Real.log τ⁻¹ ≤ c * finrank K V / finrank K W * l := by
    have := mul_le_mul_of_nonneg_left hceil hr.le
    calc Real.log τ⁻¹ = c * finrank K V / finrank K W *
          (Real.log τ⁻¹ * finrank K W / (c * finrank K V)) := by
            field_simp
      _ ≤ _ := this
  have : Real.exp (-(c * finrank K V / finrank K W * l)) ≤ τ := by
    calc Real.exp (-(c * finrank K V / finrank K W * l)) ≤ Real.exp (-Real.log τ⁻¹) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = τ := by rw [Real.log_inv, neg_neg, Real.exp_log hτ]
  exact mul_le_mul_of_nonneg_right this hn.le

end Complexity
