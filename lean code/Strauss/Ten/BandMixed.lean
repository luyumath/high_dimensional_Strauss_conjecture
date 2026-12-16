module

public import Strauss.Ten.BandBridge
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Integral.FiniteMixed

/-! Summing a finite family of waves in Lᵖ in time, with the endpoint p = 2 included. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



theorem waveMixed_ae_mem {a r : ℝ≥0∞} {μ : Measure ℝ} {G : ℝ → L2 10}
    (ha : a ≠ 0) (h : waveMixed G a r μ ≠ ⊤) :
    ∀ᵐ t ∂μ, MemLp (G t) r volume := by
  have he := TauCeti.ae_lt_top_of_eLpNorm_ne_top ha h
  exact he

theorem bands_mixed {a r : ℝ≥0∞} [Fact (1 ≤ r)] (ha : 2 ≤ a) (h₂ : 2 ≤ r) (h₄ : r ≤ 4)
    (μ : Measure ℝ) (s : Finset ℤ) (u : ℤ → ℝ → L2 10)
    (hc : ∀ j, Continuous (u j)) (hl : ∀ j t, Located j 1 (u j t))
    (hm : ∀ j, waveMixed (u j) a r μ ≠ ⊤) :
    waveMixed (fun t ↦ ∑ j ∈ s, u j t) a r μ ≤ ENNReal.ofReal bandConstant *
      (∑ j ∈ s, waveMixed (u j) a r μ ^ 2) ^ (1 / 2 : ℝ) := by
  have hp := two_pos.trans_le ha
  have hme : ∀ᵐ t ∂μ, ∀ j, MemLp (u j t) r volume :=
    ae_all_iff.mpr fun j ↦ waveMixed_ae_mem hp.ne' (hm j)
  have hs : Continuous (fun t ↦ ∑ j ∈ s, u j t) := continuous_finsetSum s fun j _ ↦ hc j
  let F (j : ℤ) (t : ℝ) := eLpNorm (u j t) r volume
  calc
    _ ≤ eLpNorm (fun t ↦ ENNReal.ofReal bandConstant *
        (∑ j ∈ s, F j t ^ 2) ^ (1 / 2 : ℝ)) a μ := by
      refine eLpNorm_mono_eNorm_ae (measurable_spatial hs.aestronglyMeasurable r).aestronglyMeasurable
        (hme.mono fun t ht ↦ ?_)
      simpa only [eNorm_eq_self] using
        bands_spatial h₂ h₄ s (fun j ↦ u j t) (fun j ↦ hl j t) ht
    _ ≤ _ := by
      rw [eLpNorm_const_mul_ennreal_of_pos hp]
      have hm' (j : ℤ) (_ : j ∈ s) : AEMeasurable (F j) μ :=
        measurable_spatial (hc j).aestronglyMeasurable r
      have he := TauCeti.eLpNorm_rpow_sum_rpow_le s hm' (t := 2) two_pos
        (by simpa only [ENNReal.ofReal_ofNat] using ha : ENNReal.ofReal 2 ≤ a)
      simp only [ENNReal.rpow_two] at he
      exact mul_le_mul_right he _

def annularWave (h k : L2 10) (j : ℤ) (t : ℝ) : L2 10 :=
  wave t (homPart j h) (homPart j k)

theorem annularWave_continuous (h k : L2 10) (j : ℤ) : Continuous (annularWave h k j) :=
  continuous_wave_L2 _ _

theorem annularWave_located (h k : L2 10) (j : ℤ) (t : ℝ) :
    Located j 1 (annularWave h k j t) := (homPart_located j h).wave (homPart_located j k) t

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem annularWave_mixed (h k : L2 10) (j : ℤ) :
    waveMixed (annularWave h k j) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≤
      annularCost p h₂ h₃ * (ENNReal.ofReal (dyad j) * ‖homPart j h‖ₑ + ‖homPart j k‖ₑ) :=
  annular_wave p h₂ h₃ (homPart_located j h) (homPart_located j k)

theorem annularWave_finite (h k : L2 10) (j : ℤ) :
    waveMixed (annularWave h k j) (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top,eNorm_ne_top⟩))
    (annularWave_mixed p h₂ h₃ h k j)

theorem annularWave_sum (h k : L2 10) (s : Finset ℤ) :
    waveMixed (fun t ↦ ∑ j ∈ s, annularWave h k j t) (ENNReal.ofReal p)
        (eRho0 p h₂ h₃) volume ≤ ENNReal.ofReal bandConstant *
      (∑ j ∈ s, waveMixed (annularWave h k j) (ENNReal.ofReal p) (eRho0 p h₂ h₃)
        volume ^ 2) ^ (1 / 2 : ℝ) :=
  bands_mixed (time_two_le p h₂) (eRho0_gt p h₂ h₃).le (eRho0_le_four p h₂ h₃)
    volume s _ (annularWave_continuous h k) (annularWave_located h k)
      (annularWave_finite p h₂ h₃ h k)

end Strauss.Ten
