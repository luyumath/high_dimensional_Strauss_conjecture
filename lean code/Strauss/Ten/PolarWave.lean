module

public import Strauss.Ten.WaveDensity

/-! Polar formulas for the kernel of the unit-frequency propagator composed with its adjoint. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter Metric PDE.Analysis

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {χ : Space 10 → ℝ}

theorem IsWaveCut.restrict_amp (hc : IsWaveCut χ) (F : ℝ → ℂ)
    (hz : ∀ r, waveAmp χ r = 0 → F r = 0) :
    (∫ r in Ioi (0:ℝ), F r) = ∫ r in (1/4:ℝ)..4, F r := by
  rw [intervalIntegral.integral_of_le (by norm_num : (1/4:ℝ) ≤ 4)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
  intro r hr
  have ho : r ∉ Ioo (1/4:ℝ) 4 := fun h ↦ hr.2 (Ioo_subset_Ioc_self h)
  exact hz r (hc.amp_zero_nhds (le_of_lt hr.1) ho).eq_of_nhds

theorem IsWaveCut.integral_radial (hc : IsWaveCut χ) (v : ℝ) (x : Space 10) :
    (∫ ξ, waveDensity χ v x ξ) = ∫ ω : Directions 10,
      oscIntegral (v + ⟪x,(ω : Space 10)⟫) (1/4) 4 (waveAmp χ) ∂surface 10 := by
  rw [integral_polar_addHaar_iterated_sphereFirst volume _ (hc.density_integrable v x)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have he : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (Space 10) - 1) •
      waveDensity χ v x (r • (ω : Space 10))) (fun r ↦
      oscillation (v + ⟪x,(ω : Space 10)⟫) r * (waveAmp χ r : ℂ)) (Ioi 0) := by
    intro r hr
    simpa only [finrank_euclideanSpace_fin,show 10-1 = (9:ℕ) by decide] using
      (hc.density_radial v x hr ω)
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  exact hc.restrict_amp _ (fun r h ↦ by simp [h])

theorem IsWaveCut.integral_angular (hc : IsWaveCut χ) (v : ℝ) (x : Space 10) :
    (∫ ξ, waveDensity χ v x ξ) = ∫ r in (1/4:ℝ)..4, (oscillation v r * (waveAmp χ r : ℂ)) *
      ∫ ω : Directions 10, oscillation r ⟪x,(ω : Space 10)⟫ ∂surface 10 := by
  rw [integral_polar_addHaar_iterated volume _ (hc.density_integrable v x)]
  refine Eq.trans ?_ (hc.restrict_amp (fun r ↦ (oscillation v r * (waveAmp χ r : ℂ)) *
    ∫ ω : Directions 10, oscillation r ⟪x,(ω : Space 10)⟫ ∂surface 10) (fun r h ↦ by simp [h]))
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  dsimp only
  rw [← integral_smul,← integral_const_mul,finrank_euclideanSpace_fin,
    show 10-1 = (9:ℕ) by decide]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ hc.density_angular v x hr ω)

end Strauss.Ten
