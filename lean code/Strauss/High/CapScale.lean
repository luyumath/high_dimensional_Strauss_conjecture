module

public import Strauss.High.CapKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! The change of variables z = Yv/P and its Jacobian on the positive half-line. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}

theorem cap_rescale (hP : 0 < P) (hY : 0 < Y) (hv : 0 ≤ v) :
    capKernel μ k P Y v =
      (P^(-k)*(P/Y)^(μ-1))*capKernel μ k 1 1 (Y/P*v) := by
  have he : P+Y*v = P*(1+1*(Y/P*v)) := by field_simp
  have hv' : P/Y*(Y/P*v) = v := by field_simp
  rw [capKernel, capKernel, he, Real.mul_rpow hP.le (by positivity)]
  have hpow : v^(μ-1) = (P/Y)^(μ-1)*(Y/P*v)^(μ-1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), hv']
  rw [hpow]
  ring

theorem cap_scale_factor (hP : 0 < P) (hY : 0 < Y) :
    (P^(-k)*(P/Y)^(μ-1))*(Y/P)⁻¹ = P^(μ-k)*Y^(-μ) := by
  rw [Real.rpow_sub (by positivity), Real.rpow_one, inv_div, mul_assoc,
    div_mul_cancel₀ _ (by positivity), Real.div_rpow hP.le hY.le,
    Real.rpow_neg hY.le, Real.rpow_neg hP.le, Real.rpow_sub hP]
  ring

theorem cap_scaled_integral (hμ : 1 ≤ μ) (hk : μ < k) (hP : 0 < P) (hY : 0 < Y) :
    (∫ v in Ioc (0:ℝ) 2, capKernel μ k P Y v) ≤
      P^(μ-k)*Y^(-μ)*(∫ z in Ioi (0:ℝ), capKernel μ k 1 1 z) := by
  have hy := div_pos hY hP
  let f := fun v => capKernel μ k 1 1 (Y/P*v)
  have hi : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 hy).mpr
    rw [mul_zero]
    exact capKernel_tail hμ hk
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact capKernel_nonneg zero_lt_one zero_le_one (mul_nonneg hy.le (le_of_lt hv))
  calc
    _ = ∫ v in Ioc (0:ℝ) 2, (P^(-k)*(P/Y)^(μ-1))*f v :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hv => cap_rescale hP hY hv.1.le)
    _ ≤ (P^(-k)*(P/Y)^(μ-1))*(∫ v in Ioi (0:ℝ), f v) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hi hn (.of_forall fun _ hv => hv.1)) (by positivity)
    _ = _ := by
      dsimp only [f]
      rw [integral_comp_mul_left_Ioi (capKernel μ k 1 1) 0 hy, mul_zero, smul_eq_mul,
        ← mul_assoc, cap_scale_factor hP hY]

end Strauss.High.Grid
end
