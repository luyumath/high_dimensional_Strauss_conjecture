module

public import Strauss.Ten.ComplexMinkowski
public import Strauss.Ten.SpatialRiesz

/-! From the spatial interpolation estimate to the time convolution in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def waveMixed (G : ℝ → L2 n) (a r : ℝ≥0∞) (μ : Measure ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eLpNorm (G t) r volume) a μ

theorem measurable_spatial {μ : Measure ℝ} {G : ℝ → L2 n}
    (hG : AEStronglyMeasurable G μ) (r : ℝ≥0∞) :
    AEMeasurable (fun t ↦ eLpNorm (G t) r volume) μ :=
  hG.aemeasurable_eLpNorm_Lp Measure.AbsolutelyContinuous.rfl r

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {χ : Space 10 → ℝ}
variable {q b : ℝ≥0∞} [hq : (eRho0 p h₂ h₃).HolderConjugate q] {G : ℝ → L2 10}

set_option maxHeartbeats 640000 in
theorem IsWaveCut.ttstar_section (hc : IsWaveCut χ) (t τ : ℝ) (f : L2 10) :
    eLpNorm (hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) f))
      (eRho0 p h₂ h₃) volume ≤ ENNReal.ofReal (hc.interpCost p h₂ h₃) *
        (‖timeKernel p h₂ h₃ (t-τ)‖ₑ * eLpNorm f q volume) := by
  have hc' := hc.interpCost_pos p h₂ h₃
  have hk := timeKernel_pos p h₂ h₃ (t-τ)
  rw [Real.eNorm_of_nonneg hk.le,← mul_assoc,← ENNReal.ofReal_mul hc'.le]
  rcases eq_or_ne (eLpNorm f q volume) ⊤ with h|h
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hc' hk)).ne']
    exact le_top
  have : q.HolderConjugate (eRho0 p h₂ h₃) := hq.symm
  exact hc.ttstar_spatial p h₂ h₃ t τ (q := q)
    (f := f) (memLp_iff.mpr (lt_top_iff_ne_top.mpr h))

theorem IsWaveCut.ttstar_convolution (hc : IsWaveCut χ) (hG : Integrable G volume) (t : ℝ) :
    eLpNorm (hc.propagator t (hc.adjointIntegral G volume)) (eRho0 p h₂ h₃) volume ≤
      ENNReal.ofReal (hc.interpCost p h₂ h₃) *
        ∫⁻ τ, ‖timeKernel p h₂ h₃ (t-τ)‖ₑ * eLpNorm (G τ) q volume := by
  rw [hc.ttstar_integral hG,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (complex_minkowski (q := q) (eRho0_ne_top p h₂ h₃)
    ((hc.propagator t).integrable_comp (hc.integrable_adjoint hG))).trans ?_
  refine lintegral_mono fun τ ↦ ?_
  exact hc.ttstar_section p h₂ h₃ (q := q) t τ (G τ)

def IsWaveCut.ttCost (hc : IsWaveCut χ) : ℝ≥0∞ :=
  ENNReal.ofReal (hc.interpCost p h₂ h₃) *
    eLpNorm (timeKernel p h₂ h₃) (ENNReal.ofReal p / 2) volume

theorem IsWaveCut.ttCost_ne_top (hc : IsWaveCut χ) : hc.ttCost p h₂ h₃ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (timeKernel_memLp p h₂ h₃).eLpNorm_lt_top.ne

theorem IsWaveCut.ttstar_mixed (hc : IsWaveCut χ) [(ENNReal.ofReal p).HolderConjugate b]
    (hG : Integrable G volume) :
    waveMixed (fun t ↦ hc.propagator t (hc.adjointIntegral G volume)) (ENNReal.ofReal p)
      (eRho0 p h₂ h₃) volume ≤ hc.ttCost p h₂ h₃ * waveMixed G b q volume := by
  have hm := measurable_spatial (hc.continuous_propagator (hc.adjointIntegral G volume)
    ).aestronglyMeasurable (μ := volume) (eRho0 p h₂ h₃)
  have hy := time_young p h₂ h₃ (q := b) (measurable_spatial hG.aestronglyMeasurable q)
  rw [IsWaveCut.ttCost,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hy (ENNReal.ofReal (hc.interpCost p h₂ h₃)))
  rw [← eLpNorm_const_mul_ennreal_of_pos (two_pos.trans_le (time_two_le p h₂))]
  refine eLpNorm_mono_eNorm hm.aestronglyMeasurable (fun t ↦ ?_)
  simpa only [eNorm_eq_self] using hc.ttstar_convolution p h₂ h₃ (q := q) hG t

end Strauss.Ten
