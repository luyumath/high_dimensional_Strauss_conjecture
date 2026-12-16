module

public import Strauss.High.TimeBump
public import Strauss.High.FlatExponential
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two derivatives of the time cutoff. The product identity below is global and uses no division by the cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



theorem timeArgument_deriv (v : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - s^2) (-2*v) v := by
  simpa [neg_mul] using ((hasDerivAt_id' v).fun_pow 2).const_sub 1

theorem timeBump_first (v : ℝ) :
    deriv timeBump v = ((1-v^2)⁻¹ ^ 2 * expNegInvGlue (1-v^2)) * (-2*v) := by
  rw [show timeBump = (expNegInvGlue ∘ fun s : ℝ => 1 - s^2) from funext timeBump_eq]
  exact ((flat_first (1-v^2)).comp v (timeArgument_deriv v)).deriv

def timeRatio (v : ℝ) : ℝ :=
  4*v^2/(1-v^2)^4 - 8*v^2/(1-v^2)^3 - 2/(1-v^2)^2

theorem timeBump_second (v : ℝ) :
    deriv (deriv timeBump) v = timeRatio v * timeBump v := by
  have h := (flat_second (1-v^2)).comp v (timeArgument_deriv v)
  have hd : HasDerivAt (fun s : ℝ => -2*s) (-2) v := by
    simpa using (hasDerivAt_id' v).const_mul (-2)
  rw [show deriv timeBump =
      (fun s : ℝ => (((fun t : ℝ => t⁻¹ ^ 2 * expNegInvGlue t) ∘
        (fun z : ℝ => 1 - z^2)) s) * (-2*s)) from funext timeBump_first,
    (h.fun_mul hd).deriv, timeRatio, timeBump_eq]
  simp only [Function.comp_apply, div_eq_mul_inv, ← inv_pow]
  ring

theorem timeBump_ratio {v : ℝ} (hv : |v| < 1) :
    deriv (deriv timeBump) v / timeBump v =
      4*v^2/(1-v^2)^4 - 8*v^2/(1-v^2)^3 - 2/(1-v^2)^2 := by
  rw [timeBump_second, mul_div_cancel_right₀ _ (timeBump_inside hv).2.ne', timeRatio]

end Strauss.High.Grid
end
