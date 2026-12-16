module

public import Strauss.Ten.HalfScale

/-! The exact power of N, both time signs and the range of the spatial exponent in 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem half_exponent : 5 - 10 / rho0 p h₂ h₃ - 1 / p = 1 := by
  linarith [(waveIndices p h₂ h₃).1]

theorem reciprocal_space_range :
    7 / 20 ≤ 1 / rho0 p h₂ h₃ ∧ 1 / rho0 p h₂ h₃ ≤ 11 / 30 := by
  have h := (waveIndices p h₂ h₃).1
  have hp : 0 < p := by linarith
  have h₁ : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h₂
  have h₂' : 1 / 3 ≤ 1 / p := one_div_le_one_div_of_le hp h₃
  rw [← mul_one_div 10 (rho0 p h₂ h₃)] at h
  constructor <;> linarith

theorem eRho0_le_four : eRho0 p h₂ h₃ ≤ 4 := by
  have hr := two_pos.trans (tenIndices p h₂ h₃).1
  have hu : rho0 p h₂ h₃ ≤ 4 := by
    linarith [(le_div_iff₀ hr).mp (reciprocal_space_range p h₂ h₃).1]
  simpa only [eRho0,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu

theorem bandDilate_waveMixed (j : ℤ) (f : L2 10) :
    waveMixed (fun t ↦ halfWavePropagator ℂ t (bandDilate j f)) (ENNReal.ofReal p)
      (eRho0 p h₂ h₃) volume = (ENNReal.ofReal (dyad j))⁻¹ *
      waveMixed (fun t ↦ halfWavePropagator ℂ t f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume := by
  have hp : 0 < p := by linarith
  have h := eLpNorm_eLpNorm_halfWavePropagator_dilateLp (dyad_pos j) f
    (ENNReal.ofReal_pos.mpr hp).ne' (eRho0 p h₂ h₃)
  have he : (↑(Module.finrank ℝ (Space 10)) : ℝ) / (eRho0 p h₂ h₃).toReal -
      Module.finrank ℝ (Space 10) / 2 + 1 / (ENNReal.ofReal p).toReal = -1 := by
    rw [toReal_eRho0,ENNReal.toReal_ofReal hp.le,finrank_euclideanSpace_fin]
    norm_num
    rw [← one_div]
    linarith [half_exponent p h₂ h₃]
  rw [he,Real.rpow_neg_one,ENNReal.ofReal_inv_of_pos (dyad_pos j)] at h
  exact h

theorem half_bound {j : ℤ} {f : L2 10} (hf : Located j 1 f) :
    waveMixed (fun t ↦ halfWavePropagator ℂ t f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      bandCut_valid.unitCost p h₂ h₃ * (ENNReal.ofReal (dyad j) * ‖f‖ₑ) := by
  have h := bandCut_valid.unit_wave p h₂ h₃ (bandDilate j f)
  rw [show (fun t ↦ bandCut_valid.propagator t (bandDilate j f)) = _ from
    funext (unit_halfWave hf),bandDilate_waveMixed,← ofReal_norm,LinearIsometryEquiv.norm_map,
    ofReal_norm] at h
  rw [mul_left_comm]
  exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr (dyad_pos j)).ne'
    ENNReal.ofReal_ne_top).mp h

theorem half_bound_neg {j : ℤ} {f : L2 10} (hf : Located j 1 f) :
    waveMixed (fun t ↦ halfWavePropagator ℂ (-t) f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      bandCut_valid.unitCost p h₂ h₃ * (ENNReal.ofReal (dyad j) * ‖f‖ₑ) := by
  have hc : Continuous (fun t ↦ halfWavePropagator ℂ t f) :=
    continuous_phasePropagator_apply sqrtNegLaplacianSymbol f
  exact (waveMixed_reverse hc.aestronglyMeasurable _ _).trans_le (half_bound p h₂ h₃ hf)

end Strauss.Ten
