module

public import Strauss.Ten.PolarWave

/-! Full pointwise dispersive estimate of the ten-dimensional unit-band kernel in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def smallCost (χ : Space 10 → ℝ) :=
  waveFactor * (2^4 * radialCost χ) * (surface 10).real univ

def largeCost (χ : Space 10 → ℝ) :=
  waveFactor * (∫ r in (1/4:ℝ)..4, |waveAmp χ r|) * (8^4 * angularCost)

variable {χ : Space 10 → ℝ}

theorem IsWaveCut.kernel_small (hc : IsWaveCut χ) {v : ℝ} (hv : 1 < |v|)
    {x : Space 10} (hx : ‖x‖ ≤ |v|/2) :
    ‖waveKernel χ v x‖ ≤ smallCost χ * (|v|^4)⁻¹ := by
  rw [norm_waveKernel,hc.integral_radial]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (Eventually.of_forall (hc.radial_small hv hx))) waveFactor_pos.le).trans_eq ?_
  unfold smallCost
  ring

theorem IsWaveCut.kernel_large (hc : IsWaveCut χ) {v : ℝ} (hv : 1 < |v|)
    {x : Space 10} (hx : |v|/2 < ‖x‖) :
    ‖waveKernel χ v x‖ ≤ largeCost χ * (|v|^4)⁻¹ := by
  rw [norm_waveKernel,hc.integral_angular]
  let D := 8^4 * angularCost * (|v|^4)⁻¹
  have hi : IntervalIntegrable (fun r ↦ |waveAmp χ r| * D) volume (1/4) 4 :=
    (hc.amp_smooth.continuous.abs.mul continuous_const).intervalIntegrable _ _
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le
    (by norm_num) ?_ hi) waveFactor_pos.le).trans_eq ?_
  · filter_upwards with r
    intro hr
    rw [norm_mul,norm_mul,norm_oscillation,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sphere_oscillation_large hv hr.1.le x hx) (abs_nonneg _)
  · rw [intervalIntegral.integral_mul_const]
    unfold largeCost D
    ring

theorem IsWaveCut.kernel_long (hc : IsWaveCut χ) {v : ℝ} (hv : 1 < |v|) (x : Space 10) :
    ‖waveKernel χ v x‖ ≤ max (smallCost χ) (largeCost χ) * (|v|^4)⁻¹ := by
  rcases le_or_gt ‖x‖ (|v|/2) with hx|hx
  · exact (hc.kernel_small hv hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))
  · exact (hc.kernel_large hv hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))

def kernelControl (χ : Space 10 → ℝ) :=
  max 1 (max (waveFactor * ∫ ξ, χ ξ ^ 2) (max (smallCost χ) (largeCost χ)))

theorem kernelControl_pos (χ : Space 10 → ℝ) : 0 < kernelControl χ :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem IsWaveCut.kernel_decay_inv (hc : IsWaveCut χ) (v : ℝ) (x : Space 10) :
    ‖waveKernel χ v x‖ ≤ (2^4 * kernelControl χ) * ((1 + |v|)^4)⁻¹ := by
  rw [le_mul_inv_iff₀ (by positivity)]
  rcases le_or_gt |v| 1 with hv|hv
  · have hC : ‖waveKernel χ v x‖ ≤ kernelControl χ :=
      (waveKernel_absolute χ v x).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|v| ≤ 2) _)
      hC (norm_nonneg _) (by positivity)
  · have hm : max (smallCost χ) (largeCost χ) ≤ kernelControl χ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hp := zero_lt_one.trans hv
    have h₁ := (le_mul_inv_iff₀ (by positivity : 0 < |v|^4)).mp (hc.kernel_long hv x)
    calc
      _ ≤ ‖waveKernel χ v x‖ * (2*|v|)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
          (norm_nonneg _)
      _ = 2^4 * (‖waveKernel χ v x‖ * |v|^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans hm) (by positivity)

theorem IsWaveCut.kernel_decay (hc : IsWaveCut χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ) (x : Space 10),
      ‖waveKernel χ v x‖ ≤ C * (1 + |v|) ^ (-(4:ℝ)) := by
  refine ⟨2^4 * kernelControl χ,mul_pos (by norm_num) (kernelControl_pos χ),fun v x ↦ ?_⟩
  rw [Real.rpow_neg (by positivity),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact hc.kernel_decay_inv v x

end Strauss.Ten
