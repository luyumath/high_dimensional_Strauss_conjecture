module

public import Strauss.High.Reuse.MeanPotential
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The unscaled time cutoff of Section 3.3 (2) and its lower bound on the central interval. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



def timeBump : ℝ → ℝ := meanPotential

theorem timeBump_eq (v : ℝ) : timeBump v = expNegInvGlue (1-v^2) := by
  simp [timeBump, meanPotential, Real.norm_eq_abs, sq_abs]

theorem timeBump_smooth : ContDiff ℝ ∞ timeBump := contDiff_meanPotential

theorem timeBump_compact : HasCompactSupport timeBump := hasCompactSupport_meanPotential

theorem timeBump_zero {v : ℝ} (hv : 1 ≤ |v|) : timeBump v = 0 :=
  meanPotential_zero (by simpa [Real.norm_eq_abs] using hv)

theorem timeBump_inside {v : ℝ} (hv : |v| < 1) :
    timeBump v = Real.exp (-1/(1-v^2)) ∧ 0 < timeBump v := by
  have hv' : 0 < 1-v^2 := by nlinarith [sq_abs v, abs_nonneg v]
  rw [timeBump_eq]
  exact ⟨by simp [expNegInvGlue, hv'.not_ge, neg_div], expNegInvGlue.pos_of_pos hv'⟩

theorem timeBump_bounds (v : ℝ) : 0 ≤ timeBump v ∧ timeBump v ≤ 1 := by
  refine ⟨meanPotential_nonneg v, ?_⟩
  rw [timeBump_eq]
  have h := expNegInvGlue.monotone (show 1-v^2 ≤ 1 from sub_le_self _ (sq_nonneg v))
  exact h.trans (by norm_num [expNegInvGlue, Real.exp_le_one_iff])

theorem timeBump_central {v : ℝ} (hv : |v| ≤ 1/2) :
    Real.exp (-4/3) ≤ timeBump v := by
  have h : (3 : ℝ)/4 ≤ 1-v^2 := by nlinarith [sq_abs v, abs_nonneg v]
  rw [timeBump_eq]
  have e : expNegInvGlue (3/4) = Real.exp (-4/3) := by
    norm_num [expNegInvGlue]
  exact e.ge.trans (expNegInvGlue.monotone h)

end Strauss.High.Grid
end
