module

public import Strauss.High.CapScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two ranges Y ≤ P and P < Y, including the degenerate radius Y = 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}

theorem cap_direct (hμ : 1 ≤ μ) (hk : 0 ≤ k) (hP : 0 < P) (hY : 0 ≤ Y) :
    (∫ v in Ioc (0:ℝ) 2, capKernel μ k P Y v) ≤ P^(-k)*(2*2^(μ-1)) := by
  have hi : IntegrableOn (fun _ : ℝ => P^(-k)*2^(μ-1)) (Ioc 0 2) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) 2, P^(-k)*2^(μ-1) := by
      refine setIntegral_mono_on (capKernel_integrable hμ hP hY) hi measurableSet_Ioc ?_
      intro v hv
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hP (le_add_of_nonneg_right (mul_nonneg hY hv.1.le))
          (neg_nonpos.mpr hk))
        (Real.rpow_le_rpow hv.1.le hv.2 (by linarith)) (Real.rpow_nonneg hv.1.le _)
        (by positivity)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, sub_zero,
        max_eq_left (by norm_num : (0:ℝ) ≤ 2)]
      ring

theorem cap_double {X Z : ℝ} (hμ : 0 ≤ μ) (hx : 0 < X) (hz : 0 < Z)
    (h : Z ≤ 2*X) : X^(-μ) ≤ 2^μ*Z^(-μ) := by
  have he := Real.rpow_le_rpow_of_nonpos hz h (neg_nonpos.mpr hμ)
  rw [Real.mul_rpow (by norm_num) hx.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← div_eq_inv_mul] at he
  rw [mul_comm (2^μ)]
  exact (div_le_iff₀ (by positivity)).mp he

def capConstant (μ k : ℝ) : ℝ :=
  2^μ*(2*2^(μ-1)+(∫ z in Ioi (0:ℝ), capKernel μ k 1 1 z))

theorem capConstant_pos (μ k : ℝ) : 0 < capConstant μ k := by
  have := capKernel_mass_nonneg μ k
  unfold capConstant
  positivity

theorem cap_integral_bound (hμ : 1 ≤ μ) (hk : μ < k) (hP : 0 < P) (hY : 0 ≤ Y) :
    (∫ v in Ioc (0:ℝ) 2, capKernel μ k P Y v) ≤
      capConstant μ k * P^(μ-k)*(P+Y)^(-μ) := by
  let J := ∫ z in Ioi (0:ℝ), capKernel μ k 1 1 z
  have hj : 0 ≤ J := capKernel_mass_nonneg _ _
  have hμ' : 0 ≤ μ := by linarith
  have hz := add_pos_of_pos_of_nonneg hP hY
  rcases le_or_gt Y P with h|h
  · have he : P^(-k) = P^(μ-k)*P^(-μ) := by
      rw [← Real.rpow_add hP]
      congr 1
      ring
    have hd := cap_double hμ' hP hz (by linarith)
    calc
      _ ≤ P^(-k)*(2*2^(μ-1)) := cap_direct hμ (by linarith) hP hY
      _ ≤ P^(μ-k)*(2^μ*(P+Y)^(-μ))*(2*2^(μ-1)+J) := by
        rw [he]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
          (le_add_of_nonneg_right hj) (by positivity) (by positivity)
      _ = _ := by unfold capConstant; dsimp only [J]; ring
  · have hy := hP.trans h
    have hd := cap_double hμ' hy hz (by linarith)
    calc
      _ ≤ P^(μ-k)*Y^(-μ)*J := cap_scaled_integral hμ hk hP hy
      _ ≤ P^(μ-k)*(2^μ*(P+Y)^(-μ))*(2*2^(μ-1)+J) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
          (le_add_of_nonneg_left (by positivity)) hj (by positivity)
      _ = _ := by unfold capConstant; dsimp only [J]; ring

end Strauss.High.Grid
end
