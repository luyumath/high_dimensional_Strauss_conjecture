/-
The first identity follows PDEAtlas, commit 5937d4df5bc85c1949eb694556b8f5225c31b8e3,
PDE/Analysis/SpecialFunctions/Exponential/FlatDerivative.lean, lines 34–36
(PDEAtlas Team, Apache 2.0, see Reuse/LICENSE.PDEAtlas and Reuse/NOTICE.PDEAtlas).
We retain the HasDerivAt conclusion. Applying the same Mathlib lemma to X²
gives the second derivative without differentiating the reciprocal at zero.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum

/-! The first two derivatives of the flat exponential, valid also at the joining point. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



theorem flat_first (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem flat_second (x : ℝ) :
    HasDerivAt (fun t : ℝ => t⁻¹ ^ 2 * expNegInvGlue t)
      (x⁻¹ ^ 2 * (x⁻¹ ^ 2 - 2*x⁻¹) * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
    ((Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) x
  have ev (t : ℝ) :
      Polynomial.eval t ((Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) = t^2 :=
    Polynomial.eval_X_pow 2
  have dv : Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ (2 : ℕ)) =
      Polynomial.C (2 : ℝ) * Polynomial.X := by
    rw [Polynomial.derivative_X_pow]
    norm_num
  simp only [dv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, ev] at h
  simpa [pow_two] using h

end Strauss.High.Grid
end
