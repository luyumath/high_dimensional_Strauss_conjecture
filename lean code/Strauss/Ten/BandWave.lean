module

public import Strauss.Ten.BandSine

/-! The full homogeneous wave estimate on each annulus in Lemma 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti
open scoped NNReal

namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {j : ℤ} {h k : L2 10}

theorem half_reflect_bound {w : ℝ → L2 10} (hw : AEStronglyMeasurable w volume)
    (f : L2 10) (h : ∀ t, eLpNorm (w t) (eRho0 p h₂ h₃) volume ≤ (2 : ℝ≥0∞)⁻¹ *
      (eLpNorm (halfWavePropagator ℂ t f) (eRho0 p h₂ h₃) volume +
        eLpNorm (halfWavePropagator ℂ (-t) f) (eRho0 p h₂ h₃) volume)) :
    waveMixed w (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      waveMixed (fun t ↦ halfWavePropagator ℂ t f) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume := by
  have hu : Continuous (fun t ↦ halfWavePropagator ℂ t f) :=
    continuous_phasePropagator_apply sqrtNegLaplacianSymbol f
  have he := eLpNorm_eLpNorm_le_mul_two_mul hw hu.aestronglyMeasurable
    (ENNReal.one_lt_two.le.trans (time_two_le p h₂)) h
  rwa [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul] at he

theorem band_cos_bound (hh : Located j 1 h) :
    waveMixed (fun t ↦ waveCosPropagator ℂ t h) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      bandCut_valid.unitCost p h₂ h₃ * (ENNReal.ofReal (dyad j) * ‖h‖ₑ) := by
  refine (half_reflect_bound p h₂ h₃ (continuous_waveCosPropagator_apply h).aestronglyMeasurable
    h ?_).trans (half_bound p h₂ h₃ hh)
  intro t
  simpa only [ENNReal.LpAddConst_of_one_le (Fact.out : 1 ≤ eRho0 p h₂ h₃),mul_one] using
    eLpNorm_waveCosPropagator_le_halfWavePropagator (eRho0 p h₂ h₃) t h

theorem band_sin_bound (hk : Located j 1 k) :
    waveMixed (fun t ↦ waveSinPropagator ℂ t k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      (bandCut_valid.unitCost p h₂ h₃ * 2) * ‖k‖ₑ := by
  refine (half_reflect_bound p h₂ h₃ (continuous_waveSinPropagator_apply k).aestronglyMeasurable
    (bandInverse hk) (fun t ↦ band_sine_point hk t Fact.out)).trans
    ((half_bound p h₂ h₃ (bandInverse_located hk)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_right (bandInverse_scaled hk) _

def annularCost : ℝ≥0 :=
  (bandCut_valid.unitCost p h₂ h₃).toNNReal + (bandCut_valid.unitCost p h₂ h₃).toNNReal * 2

theorem annular_wave (hh : Located j 1 h) (hk : Located j 1 k) :
    waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      annularCost p h₂ h₃ * (ENNReal.ofReal (dyad j) * ‖h‖ₑ + ‖k‖ₑ) := by
  have hc := bandCut_valid.unitCost_ne_top p h₂ h₃
  simp only [waveMixed,wave_eq_propagators,annularCost]
  refine eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le
    (ENNReal.one_lt_two.le.trans (time_two_le p h₂)) Fact.out ?_ ?_
  · rw [ENNReal.coe_toNNReal hc]
    exact band_cos_bound p h₂ h₃ hh
  · rw [ENNReal.coe_mul,ENNReal.coe_toNNReal hc,ENNReal.coe_ofNat]
    exact band_sin_bound p h₂ h₃ hk

end Strauss.Ten
