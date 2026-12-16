module

public import Strauss.High.TimeDerivatives
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The quotient of the second derivative by the positive cutoff, in the variable d = 1 - v². -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



def timeRatioAt (d : ℝ) : ℝ :=
  (d^4)⁻¹ * (4*(1-d) - 8*(1-d)*d - 2*d^2)

theorem timeRatio_eq {v : ℝ} (hv : |v| < 1) : timeRatio v = timeRatioAt (1-v^2) := by
  have h : 0 < 1-v^2 := by nlinarith [sq_abs v, abs_nonneg v]
  unfold timeRatio timeRatioAt
  field_simp
  ring

theorem timeRatioAt_limit : Tendsto timeRatioAt (𝓝[>] (0 : ℝ)) atTop := by
  have hd : Tendsto (fun d : ℝ => d^4) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun d : ℝ => d^4) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact pow_pos (show 0 < d from hd) 4
  have hn : Tendsto (fun d : ℝ => 4*(1-d) - 8*(1-d)*d - 2*d^2) (𝓝[>] 0) (𝓝 4) := by
    have h : Continuous (fun d : ℝ => 4*(1-d) - 8*(1-d)*d - 2*d^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact (tendsto_inv_nhdsGT_zero.comp hd).atTop_mul_pos (by norm_num : (0 : ℝ) < 4) hn

theorem timeBump_ratio_limit {a : ℝ} (ha : a^2 = 1) :
    Tendsto (fun v => deriv (deriv timeBump) v / timeBump v)
      (𝓝[Ioo (-1) 1] a) atTop := by
  have hd : Tendsto (fun v : ℝ => 1-v^2) (𝓝[Ioo (-1) 1] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun v : ℝ => 1-v^2) := by fun_prop
      simpa [ha] using (h.tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioo (-1) 1))
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : |v| < 1 := abs_lt.mpr hv
      exact show 0 < 1-v^2 by nlinarith [sq_abs v, abs_nonneg v]
  apply (timeRatioAt_limit.comp hd).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : |v| < 1 := abs_lt.mpr hv
  exact (timeRatio_eq hv').symm.trans (timeBump_ratio hv').symm

end Strauss.High.Grid
end
