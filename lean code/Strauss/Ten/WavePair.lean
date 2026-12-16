module

public import Strauss.Ten.WaveYoung

/-! The time restriction and mixed Hölder inequality for the quadratic form in 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem integral_pair_mixed {a b r q : ℝ≥0∞} [a.HolderConjugate b] [r.HolderConjugate q]
    {μ : Measure ℝ} {F G : ℝ → L2 n}
    (hf : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable G μ) :
    ‖∫ t, inner ℂ (F t) (G t) ∂μ‖ₑ ≤ waveMixed F a r μ * waveMixed G b q μ := by
  have hu := measurable_spatial hf r
  have hv := measurable_spatial hg q
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := a) (q := b) (r := 1)
    (fun x y : ℝ≥0∞ ↦ x * y) 1
    (fun _ _ ↦ (hu.mul hv).aestronglyMeasurable)
    hu.aestronglyMeasurable hv.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
      simp only [eNorm_eq_self,one_mul,le_refl])
  rw [one_mul,eLpNorm_one_eq_lintegral_eNorm (f := fun t ↦ eLpNorm (F t) r volume * eLpNorm (G t) q volume)
    (hu.mul hv).aestronglyMeasurable] at hh
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ hh)
  refine lintegral_mono fun t ↦ ?_
  rw [eNorm_eq_self]
  exact inner_spatial _ _

variable {χ : Space 10 → ℝ} {G : ℝ → L2 10} {S : Set ℝ}

theorem waveMixed_indicator {F : ℝ → L2 n} (hS : MeasurableSet S) (a r : ℝ≥0∞) :
    waveMixed (S.indicator F) a r volume = waveMixed F a r (volume.restrict S) := by
  unfold waveMixed
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  congr 1
  funext t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,
      eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),eLpNorm_zero]

theorem IsWaveCut.adjoint_indicator (hc : IsWaveCut χ) (hS : MeasurableSet S) :
    hc.adjointIntegral (S.indicator G) volume = hc.adjointIntegral G (volume.restrict S) := by
  unfold adjointIntegral
  rw [← integral_indicator hS]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,map_zero])

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {b q : ℝ≥0∞} [(ENNReal.ofReal p).HolderConjugate b]
  [(eRho0 p h₂ h₃).HolderConjugate q]

theorem IsWaveCut.ttstar_restrict (hc : IsWaveCut χ) (hS : MeasurableSet S)
    (hG : IntegrableOn G S volume) :
    waveMixed (fun t ↦ hc.propagator t (hc.adjointIntegral G (volume.restrict S)))
      (ENNReal.ofReal p) (eRho0 p h₂ h₃) (volume.restrict S) ≤
      hc.ttCost p h₂ h₃ * waveMixed G b q (volume.restrict S) := by
  have h := hc.ttstar_mixed p h₂ h₃ (b := b) (q := q) ((integrable_indicator_iff hS).mpr hG)
  rw [hc.adjoint_indicator hS,waveMixed_indicator hS] at h
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h

end Strauss.Ten
