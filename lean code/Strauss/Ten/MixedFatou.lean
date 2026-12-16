module

public import Strauss.Ten.HomUniform
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Integral.FatouMixed

/-! Identify the mixed-norm limit of 5.A9 directly with the L²-valued limit. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {μ : Measure ℝ} {a r : ℝ≥0∞}

theorem spatial_min_tendsto {u : ℕ → L2 n} {v : L2 n} (h : Tendsto u atTop (𝓝 v))
    (r : ℝ≥0∞) :
    Tendsto (fun m ↦ min (eLpNorm (u m) r volume) (eLpNorm v r volume))
      atTop (𝓝 (eLpNorm v r volume)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · exact (h.eventually (TauCeti.lowerSemicontinuous_eLpNorm_Lp
      Measure.AbsolutelyContinuous.rfl r v b hb)).mono fun _ hm ↦ lt_min hm hb
  · exact .of_forall fun _ ↦ (min_le_right _ _).trans_lt hb

theorem waveMixed_le_of_tendsto {u : ℕ → ℝ → L2 n} {v : ℝ → L2 n} {C : ℝ≥0∞}
    (hu : ∀ m, AEStronglyMeasurable (u m) μ) (hv : AEStronglyMeasurable v μ)
    (h : ∀ᵐ t ∂μ, Tendsto (fun m ↦ u m t) atTop (𝓝 (v t)))
    (hc : ∀ᶠ m in atTop, waveMixed (u m) a r μ ≤ C) :
    waveMixed v a r μ ≤ C := by
  let g (m : ℕ) (t : ℝ) := min (eLpNorm (u m t) r volume) (eLpNorm (v t) r volume)
  have hg : ∀ m, AEMeasurable (g m) μ := fun m ↦
    (measurable_spatial (hu m) r).min (measurable_spatial hv r)
  refine (eLpNorm_le_liminf_eLpNorm_of_ae_tendsto hg
    (h.mono fun t ht ↦ spatial_min_tendsto ht r)).trans ?_
  apply liminf_le_of_frequently_le'
  refine (hc.mono fun m hm ↦ le_trans ?_ hm).frequently
  refine eLpNorm_mono_eNorm_ae (hg m).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  simp only [g,eNorm_eq_self,min_le_iff,le_refl,true_or]

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem wave_remainder (h k : L2 10) (l : ℕ) (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ wave t h k - annularPartial h k l t)
      (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ ≤ mixedTail p h₂ h₃ h k l := by
  refine waveMixed_le_of_tendsto
    (u := fun m t ↦ annularPartial h k m t - annularPartial h k l t)
    (fun m ↦ ((annularPartial_continuous h k m).sub
      (annularPartial_continuous h k l)).aestronglyMeasurable)
    ((continuous_wave_L2 h k).sub (annularPartial_continuous h k l)).aestronglyMeasurable
    (.of_forall fun t ↦ (annularPartial_tendsto h k t).sub_const _) ?_
  exact (eventually_ge_atTop l).mono fun _ hlm ↦ annularPartial_tail p h₂ h₃ h k hlm hμ

theorem wave_mixed_tendsto {h : L2 10} (hh : MemHs 1 h) (k : L2 10) (hμ : μ ≤ volume) :
    Tendsto (fun l ↦ waveMixed (fun t ↦ wave t h k - annularPartial h k l t)
      (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mixedTail_zero p h₂ h₃ hh k) (fun _ ↦ bot_le) (fun l ↦ wave_remainder p h₂ h₃ h k l hμ)

theorem wave_mixed_energy (h k : L2 10) (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ wave t h k) (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ ≤
      (bandPrice p h₂ h₃ * ∑' j, bandEnergy h k j) ^ (2 : ℝ)⁻¹ := by
  refine waveMixed_le_of_tendsto
    (fun m ↦ (annularPartial_continuous h k m).aestronglyMeasurable)
    (continuous_wave_L2 h k).aestronglyMeasurable
    (.of_forall fun t ↦ annularPartial_tendsto h k t) (.of_forall fun m ↦ ?_)
  exact eRoot_bound ((annularWave_sum_sq p h₂ h₃ h k (bandWindow m) hμ).trans
    (mul_le_mul_right (sum_le_tsum _) _))

end Strauss.Ten
