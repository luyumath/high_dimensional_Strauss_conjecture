module

public import Strauss.Ten.FreeStrichartz

/-! The retarded integrand on [0,∞), including the endpoint t = τ in the time restriction. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {F : ℝ → L2 n} {t τ : ℝ}

def retardedWave (F : ℝ → L2 n) (t τ : ℝ) : L2 n :=
  if τ ≤ t then wave (t-τ) 0 (F τ) else 0

theorem retardedWave_source (F : ℝ → L2 n) (t : ℝ) :
    retardedWave F t = (Iic t).indicator (fun τ ↦ wave (t-τ) 0 (F τ)) := by
  funext τ
  simp only [retardedWave,indicator,mem_Iic]

theorem retardedWave_time (F : ℝ → L2 n) (τ : ℝ) :
    (fun t ↦ retardedWave F t τ) = (Ici τ).indicator (fun t ↦ wave (t-τ) 0 (F τ)) := by
  funext t
  simp only [retardedWave,indicator,mem_Ici]

theorem source_interval (hF : Integrable F forwardTime) (ht : 0 ≤ t) :
    IntervalIntegrable F volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    ((show IntegrableOn F (Ici 0) volume from hF).mono_set Icc_subset_Ici_self)

theorem retardedWave_integrable (hF : Integrable F forwardTime) (ht : 0 ≤ t) :
    Integrable (retardedWave F t) forwardTime := by
  rw [retardedWave_source,integrable_indicator_iff measurableSet_Iic,IntegrableOn,
    forwardTime,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ici]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
    (duhamel_integrable (source_interval hF ht))

theorem duhamel_retarded (F : ℝ → L2 n) (ht : 0 ≤ t) :
    duhamel F t = ∫ τ, retardedWave F t τ ∂forwardTime := by
  rw [duhamel_wave,intervalIntegral.integral_of_le ht,retardedWave_source,
    integral_indicator measurableSet_Iic,forwardTime,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ici,integral_Icc_eq_integral_Ioc]

theorem shift_forwardTime (τ : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t-τ) (volume.restrict (Ici τ)) forwardTime := by
  have he : (fun t : ℝ ↦ t-τ) ⁻¹' Ici 0 = Ici τ := by ext t; simp
  simpa only [he] using (measurePreserving_sub_right volume τ).restrict_preimage
    (measurableSet_Ici (a := (0:ℝ)))

theorem waveMixed_shift (τ : ℝ) (a r : ℝ≥0∞) (hF : AEStronglyMeasurable F forwardTime) :
    waveMixed (fun t ↦ F (t-τ)) a r (volume.restrict (Ici τ)) =
      waveMixed F a r forwardTime :=
  eLpNorm_comp_measurePreserving (measurable_spatial hF r).aestronglyMeasurable
    (shift_forwardTime τ)

theorem waveMixed_indicator_measure {S : Set ℝ} (hS : MeasurableSet S) (a r : ℝ≥0∞)
    (μ : Measure ℝ) :
    waveMixed (S.indicator F) a r μ = waveMixed F a r (μ.restrict S) := by
  unfold waveMixed
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  congr 1
  funext t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht,indicator_of_mem ht]
  · rw [indicator_of_notMem ht,indicator_of_notMem ht,
      eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),eLpNorm_zero]

theorem retardedWave_restrict (F : ℝ → L2 n) (hτ : 0 ≤ τ) (a r : ℝ≥0∞) :
    waveMixed (fun t ↦ retardedWave F t τ) a r forwardTime =
      waveMixed (fun t ↦ wave (t-τ) 0 (F τ)) a r (volume.restrict (Ici τ)) := by
  rw [retardedWave_time,waveMixed_indicator_measure measurableSet_Ici,forwardTime,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hτ)]

theorem retardedWave_bound (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
    (F : ℝ → L2 10) (τ : ℝ) :
    waveMixed (fun t ↦ wave (t-τ) 0 (F τ)) (ENNReal.ofReal p) (eRho0 p h₂ h₃)
      (volume.restrict (Ici τ)) ≤ ENNReal.ofReal (freeCost p h₂ h₃) * ‖F τ‖ₑ := by
  have hm : AEStronglyMeasurable (fun t ↦ wave t 0 (F τ)) forwardTime :=
    (continuous_wave_L2 0 (F τ)).aestronglyMeasurable
  refine (waveMixed_shift τ _ _ hm).trans_le ?_
  simpa only [gradientNorm_zero,zero_add] using
    wave_mixed_bound p h₂ h₃ 0 (F τ) (μ := forwardTime) Measure.restrict_le_self

end Strauss.Ten
