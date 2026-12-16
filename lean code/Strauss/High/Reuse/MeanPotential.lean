/-
Selected from openai/math, 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/Analysis/PDE/Concentration/MeanKernel.lean, lines 8–11, 15–17,
25–26, 32–35, 45–51, 61–62. Apache 2.0 (see LICENSE.OpenAI).
Imports, module visibility and namespace adapted for Lean 4.36.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Strauss.High.Grid

open Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem contDiff_meanPotential : ContDiff ℝ ∞ (meanPotential : E → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_nonneg (x : E) : 0 ≤ meanPotential x := expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_zero {x : E} (hx : 1 ≤ ‖x‖) : meanPotential x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_support : tsupport (meanPotential : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanPotential_zero (le_of_lt (lt_of_not_ge hn)))

theorem hasCompactSupport_meanPotential : HasCompactSupport (meanPotential : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanPotential_support

end Strauss.High.Grid
