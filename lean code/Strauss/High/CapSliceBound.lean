module

public import Strauss.High.CapSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integral in the axial coordinate v, before multiplication by the area of the transverse sphere. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}

theorem cap_slice_control (hμ : 1 ≤ μ) (hk : μ < k) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (hP : 0 < P) (hY : 0 ≤ Y)
    (h : ∀ v ∈ Ioc (0:ℝ) 2, capSlice μ k N t r v ≤ C*capKernel μ k P Y v) :
    (∫ v in Ioc (0:ℝ) 2, capSlice μ k N t r v) ≤
      C*(capConstant μ k * P^(μ-k)*(P+Y)^(-μ)) := by
  calc
    _ ≤ ∫ v in Ioc (0:ℝ) 2, C*capKernel μ k P Y v :=
      setIntegral_mono_on (capSlice_integrable hμ hN)
        ((capKernel_integrable hμ hP hY).const_mul C) measurableSet_Ioc h
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (cap_integral_bound hμ hk hP hY) hC

theorem cap_slice_bound (hμ : 1 ≤ μ) (hk : μ < k) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (hrR : r ≤ t+R) :
    (∫ v in Ioc (0:ℝ) 2, capSlice μ k N t r v) ≤
      (2^(μ-1)*capConstant μ k) *
        (if r ≤ t then (1+N*(t-r))^(μ-k)*(1+N*t)^(-μ)
         else (1+N*R)^k*(1+N*r)^(-μ)) := by
  have hY := mul_nonneg hN hr
  split
  next h =>
    have ht := sub_nonneg.mpr h
    have he := cap_slice_control hμ hk hN (by positivity : (0:ℝ) ≤ 2^(μ-1))
      (by positivity : 0 < 1+N*(t-r)) hY (fun _ => cap_inside hμ hN hr h)
    rw [show 1+N*(t-r)+N*r = 1+N*t by ring] at he
    exact he.trans_eq (by ring)
  next h =>
    have hR : 0 ≤ R := by linarith
    have he := cap_slice_control hμ hk hN (by positivity : (0:ℝ) ≤ 2^(μ-1)*(1+N*R)^k)
      zero_lt_one hY (fun _ => cap_outside hμ (by linarith) hN hr hR hrR)
    rw [Real.one_rpow] at he
    exact he.trans_eq (by ring)

end Strauss.High.Grid
end
