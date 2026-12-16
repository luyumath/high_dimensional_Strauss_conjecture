module

public import Strauss.Ten.WaveCut

/-! The radial phase and four integrations by parts in the small spatial region. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Metric

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {χ : Space 10 → ℝ}

theorem IsWaveCut.amp_continuous (hc : IsWaveCut χ) (j : ℕ) :
    Continuous (iteratedDeriv j (waveAmp χ)) :=
  hc.amp_smooth.continuous_iteratedDeriv j (by simp)

theorem IsWaveCut.amp_deriv (hc : IsWaveCut χ) (j : ℕ) (r : ℝ) :
    HasDerivAt (iteratedDeriv j (waveAmp χ)) (iteratedDeriv (j+1) (waveAmp χ) r) r := by
  rw [iteratedDeriv_succ]
  exact (hc.amp_smooth.differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) r).hasDerivAt

theorem IsWaveCut.radial_four (hc : IsWaveCut χ) {k : ℝ} (hk : k ≠ 0) :
    oscIntegral k (1/4) 4 (waveAmp χ) =
      (Complex.I / k) ^ 4 * oscIntegral k (1/4) 4 (iteratedDeriv 4 (waveAmp χ)) := by
  simpa only [iteratedDeriv_zero] using
    (osc_four_vanishing (g := fun j ↦ iteratedDeriv j (waveAmp χ))
      (a := 1/4) (b := 4) (by norm_num) hk (fun j _ ↦ (hc.amp_continuous j).continuousOn)
      (fun j _ r _ ↦ hc.amp_deriv j r)
      ((hc.amp_continuous 4).intervalIntegrable _ _) (fun j _ ↦ hc.amp_endpoints j))

def radialCost (χ : Space 10 → ℝ) := ∫ r in (1/4:ℝ)..4, |iteratedDeriv 4 (waveAmp χ) r|

theorem radialCost_nonneg (χ : Space 10 → ℝ) : 0 ≤ radialCost χ :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ abs_nonneg _)

theorem radial_phase_lower {v : ℝ} {x : Space 10} (hx : ‖x‖ ≤ |v|/2) (ω : Directions 10) :
    |v|/2 ≤ |v + ⟪x,(ω : Space 10)⟫| := by
  have h := abs_real_inner_le_norm x (ω : Space 10)
  rw [mem_sphere_zero_iff_norm.mp ω.property,mul_one] at h
  have ht := abs_add_le (v + ⟪x,(ω : Space 10)⟫) (-⟪x,(ω : Space 10)⟫)
  rw [add_neg_cancel_right,abs_neg] at ht
  linarith

theorem IsWaveCut.radial_small (hc : IsWaveCut χ) {v : ℝ} (hv : 1 < |v|)
    {x : Space 10} (hx : ‖x‖ ≤ |v|/2) (ω : Directions 10) :
    ‖oscIntegral (v + ⟪x,(ω : Space 10)⟫) (1/4) 4 (waveAmp χ)‖ ≤
      (2^4 * radialCost χ) * (|v|^4)⁻¹ := by
  have hl := radial_phase_lower hx ω
  have hp : 0 < |v|/2 := by linarith
  have hk := hp.trans_le hl
  refine (osc_four_le (by norm_num) (hc.radial_four (abs_pos.mp hk))).trans ?_
  calc
    _ ≤ ((|v|/2)^4)⁻¹ * radialCost χ :=
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_left₀ hp.le hl 4)) (radialCost_nonneg _)
    _ = _ := by rw [div_pow,inv_div,div_eq_mul_inv]; ring

end Strauss.Ten
