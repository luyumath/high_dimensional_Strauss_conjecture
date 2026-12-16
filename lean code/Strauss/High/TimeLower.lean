module

public import Strauss.High.TimeRatio
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second derivative bound on the full real line, including the two endpoints of the support. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



theorem timeRatioAt_lower :
    ∃ A : ℝ, 0 < A ∧ ∀ d ∈ Ioc (0 : ℝ) 1, -A ≤ timeRatioAt d := by
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 ≤ timeRatioAt d :=
    timeRatioAt_limit.eventually (eventually_ge_atTop 0)
  obtain ⟨a,ha,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  have hcont : ContinuousOn timeRatioAt (Icc a 1) := by
    have hinv : ContinuousOn (fun d : ℝ => (d^4)⁻¹) (Icc a 1) :=
      (show ContinuousOn (fun d : ℝ => d^4) (Icc a 1) from
        (by fun_prop)).inv₀ (fun d hd => (pow_pos (lt_of_lt_of_le ha hd.1) 4).ne')
    exact hinv.mul (show ContinuousOn (fun d : ℝ => 4*(1-d) - 8*(1-d)*d - 2*d^2)
      (Icc a 1) from (by fun_prop))
  obtain ⟨b,hb⟩ := isCompact_Icc.bddBelow_image hcont
  refine ⟨|b|+1, by positivity, fun d hd => ?_⟩
  rcases lt_or_ge d a with h | h
  · exact le_trans (by linarith [abs_nonneg b] : -(|b|+1) ≤ 0) (hnear ⟨hd.1,h⟩)
  · exact le_trans (by linarith [neg_abs_le b] : -(|b|+1) ≤ b) (hb ⟨d,⟨h,hd.2⟩,rfl⟩)

theorem timeBump_lower :
    ∃ A : ℝ, 0 < A ∧ ∀ v, -A * timeBump v ≤ deriv (deriv timeBump) v := by
  obtain ⟨A,hA,hd⟩ := timeRatioAt_lower
  refine ⟨A,hA,fun v => ?_⟩
  rw [timeBump_second]
  rcases lt_or_ge |v| 1 with hv | hv
  · rw [timeRatio_eq hv]
    apply mul_le_mul_of_nonneg_right _ (timeBump_bounds v).1
    exact hd _ ⟨by nlinarith [sq_abs v, abs_nonneg v], sub_le_self _ (sq_nonneg v)⟩
  · simp only [timeBump_zero hv, mul_zero, le_refl]

end Strauss.High.Grid
end
