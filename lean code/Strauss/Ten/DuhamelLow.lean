module

public import Strauss.Ten.TimeMinkowski

/-! The L¹ L² forcing estimate of §5 by two applications of Minkowski and translation. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ}

theorem waveMixed_congr {μ : Measure ℝ} {F G : ℝ → L2 n}
    (h : F =ᵐ[μ] G) (a r : ℝ≥0∞) : waveMixed F a r μ = waveMixed G a r μ :=
  eLpNorm_congr_ae (h.mono fun _ he ↦ congrArg (fun f : L2 n ↦ eLpNorm f r volume) he)

theorem retardedWave_meas {F : ℝ → L2 n} (hF : AEStronglyMeasurable F forwardTime) :
    AEStronglyMeasurable (fun z : ℝ × ℝ ↦ retardedWave F z.1 z.2)
      (forwardTime.prod forwardTime) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (z.1-z.2,F z.2))
      (forwardTime.prod forwardTime) :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hF.comp_snd
  have hg := (continuous_waveSinPropagator_uncurry
    (E := Space n) (F := ℂ)).comp_aestronglyMeasurable hm
  have he := hg.indicator (s := {z : ℝ × ℝ | z.2 ≤ z.1})
    (measurableSet_le measurable_snd measurable_fst)
  refine he.congr (.of_forall fun z ↦ ?_)
  by_cases hz : z.2 ≤ z.1 <;> simp [indicator,retardedWave,hz,wave_zero_data_left]

theorem duhamel_retarded_ae (F : ℝ → L2 n) :
    duhamel F =ᵐ[forwardTime] fun t ↦ ∫ τ, retardedWave F t τ ∂forwardTime :=
  ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ duhamel_retarded F ht

theorem duhamel_meas {F : ℝ → L2 n} (hF : AEStronglyMeasurable F forwardTime) :
    AEStronglyMeasurable (duhamel F) forwardTime :=
  (retardedWave_meas hF).integral_prod_right'.congr (duhamel_retarded_ae F).symm

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {F : ℝ → L2 10}

theorem duhamel_minkowski (hF : Integrable F forwardTime) :
    waveMixed (duhamel F) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
      ∫⁻ τ, waveMixed (fun t ↦ wave (t-τ) 0 (F τ))
        (ENNReal.ofReal p) (eRho0 p h₂ h₃) (volume.restrict (Ici τ)) ∂forwardTime := by
  rw [waveMixed_congr (duhamel_retarded_ae F)]
  refine (waveMixed_integral (by linarith : 1 ≤ p) Fact.out (eRho0_ne_top p h₂ h₃)
    (retardedWave_meas hF.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici (fun _ ht ↦ retardedWave_integrable hF ht))).trans_eq ?_
  exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ici
    fun _ ht ↦ retardedWave_restrict F ht _ _)

theorem duhamel_low (hF : Integrable F forwardTime) :
    waveMixed (duhamel F) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
      ENNReal.ofReal (freeCost p h₂ h₃) * eLpNorm F 1 forwardTime := by
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (duhamel_minkowski p h₂ h₃ hF).trans
    (lintegral_mono fun τ ↦ retardedWave_bound p h₂ h₃ F τ)

theorem duhamel_low_finite (hF : Integrable F forwardTime) :
    waveMixed (duhamel F) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_one_iff_integrable.mpr hF).eLpNorm_ne_top) (duhamel_low p h₂ h₃ hF)

end Strauss.Ten
