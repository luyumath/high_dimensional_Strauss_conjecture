module

public import Strauss.Free.Wave
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.Duhamel.Basic

/-! Identification of both terms of (5.11) on the project's L² space. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Set TauCeti
open scoped ENNReal Interval

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem cosSymbol_eq (t : ℝ) (η : Space n) :
    waveCosSymbol t η = (cosine t η : ℂ) := by
  rw [waveCosSymbol_apply, cosine, norm_xi, sqrtNegLaplacianSymbol_apply]

theorem sinSymbol_eq (t : ℝ) (η : Space n) :
    waveSinSymbol t η = (sine t η : ℂ) := by
  rw [waveSinSymbol_apply, sine, norm_xi, sqrtNegLaplacianSymbol_apply, Complex.ofReal_mul]

theorem sinSymbol_zero (t : ℝ) : waveSinSymbol t (0 : Space n) = (t : ℂ) := by
  rw [sinSymbol_eq,sine_zero_frequency]

theorem wave_eq_propagators (t : ℝ) (h k : L2 n) :
    wave t h k = waveCosPropagator ℂ t h + waveSinPropagator ℂ t k := by
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  change (𝓕 (wave t h k) : L2 n) = 𝓕 (waveCosPropagator ℂ t h + waveSinPropagator ℂ t k)
  rw [FourierTransform.fourier_add]
  apply Lp.ext
  filter_upwards [fourier_wave t h k, coeFn_fourier_waveCosPropagator t h,
    coeFn_fourier_waveSinPropagator t k,
    Lp.coeFn_add (𝓕 (waveCosPropagator ℂ t h)) (𝓕 (waveSinPropagator ℂ t k))]
    with η hw hc hs ha
  rw [hw,ha,Pi.add_apply,hc,hs,cosSymbol_eq,sinSymbol_eq,Complex.real_smul,Complex.real_smul]
  rfl

theorem wave_zero_data_left (t : ℝ) (k : L2 n) :
    wave t 0 k = waveSinPropagator ℂ t k := by rw [wave_eq_propagators,map_zero,zero_add]

theorem continuous_wave_L2 (h k : L2 n) : Continuous (fun t ↦ wave t h k) := by
  simp_rw [wave_eq_propagators]
  exact (continuous_waveCosPropagator_apply h).add (continuous_waveSinPropagator_apply k)

def duhamel (F : ℝ → L2 n) (t : ℝ) : L2 n := waveDuhamelSolution ℂ 0 0 F t

theorem duhamel_def (F : ℝ → L2 n) (t : ℝ) :
    duhamel F t = ∫ τ in (0:ℝ)..t, waveSinPropagator ℂ (t-τ) (F τ) := by
  rw [duhamel,waveDuhamelSolution_def,map_zero,map_zero,zero_add,zero_add]

theorem duhamel_wave (F : ℝ → L2 n) (t : ℝ) :
    duhamel F t = ∫ τ in (0:ℝ)..t, wave (t-τ) 0 (F τ) := by
  simp_rw [duhamel_def,wave_zero_data_left]

theorem duhamel_zero (F : ℝ → L2 n) : duhamel F 0 = 0 := waveDuhamelSolution_zero _ _ _

theorem duhamel_congr {F G : ℝ → L2 n} {t : ℝ} (h : F =ᵐ[volume.restrict (Ι 0 t)] G) :
    duhamel F t = duhamel G t := waveDuhamelSolution_congr_ae _ _ h

theorem duhamel_integrable {F : ℝ → L2 n} {t : ℝ} (h : IntervalIntegrable F volume 0 t) :
    IntervalIntegrable (fun τ ↦ wave (t-τ) 0 (F τ)) volume 0 t := by
  simp_rw [wave_zero_data_left]
  exact h.waveSinPropagator_sub_apply

theorem norm_duhamel_le {F : ℝ → L2 n} {t : ℝ} (h : IntervalIntegrable F volume 0 t) :
    ‖duhamel F t‖ ≤ |t| * ∫ τ in Ι 0 t, ‖F τ‖ := by
  simpa only [duhamel,norm_zero,mul_zero,zero_add] using
    norm_waveDuhamelSolution_le_mul_setIntegral 0 0 h.norm

theorem continuousOn_duhamel {F : ℝ → L2 n} {T : ℝ} (hT : 0 ≤ T)
    (h : IntegrableOn F (Icc 0 T)) : ContinuousOn (duhamel F) (Icc 0 T) :=
  continuousOn_waveDuhamelSolution_of_integrableOn 0 0 le_rfl hT h

end Strauss.Ten
