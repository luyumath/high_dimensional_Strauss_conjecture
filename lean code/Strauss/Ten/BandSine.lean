module

public import Strauss.Ten.BandInverse
public import Strauss.Ten.Vendor.TauCompat.Analysis.Fourier.WaveMixedEstimate

/-! Recover the sine propagator by subtracting the two half waves of the inverse derivative. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free



variable {j : ℤ} {k : L2 10}

theorem annular_sine_identity (t : ℝ) (η : Space 10) (a : ℂ)
    (ha : a ≠ 0 → η ∈ shell j 1) :
    waveSinSymbol t η * a = (2 * Complex.I)⁻¹ *
      (phaseSymbol sqrtNegLaplacianSymbol t η * (‖xi η‖⁻¹ • a) -
       phaseSymbol sqrtNegLaplacianSymbol (-t) η * (‖xi η‖⁻¹ • a)) := by
  rcases eq_or_ne a 0 with rfl|h
  · simp
  have hp : 0 < ‖xi η‖ := (dyad_pos _).trans_le (ha h).1
  have he : sqrtNegLaplacianSymbol η = ‖xi η‖ := by rw [sqrtNegLaplacianSymbol_apply,norm_xi]
  rw [← sub_mul,halfWave_phase_sub,← sqrtNegLaplacianSymbol_mul_waveSinSymbol,he,
    Complex.real_smul,Complex.ofReal_inv]
  have hx := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [Complex.I_ne_zero]

theorem band_sine_eq (hk : Located j 1 k) (t : ℝ) :
    waveSinPropagator ℂ t k = (2 * Complex.I)⁻¹ •
      (halfWavePropagator ℂ t (bandInverse hk) -
       halfWavePropagator ℂ (-t) (bandInverse hk)) := by
  apply (Lp.fourierTransformₗᵢ (Space 10) ℂ).injective
  change 𝓕 (waveSinPropagator ℂ t k) = 𝓕 ((2 * Complex.I)⁻¹ •
    (halfWavePropagator ℂ t (bandInverse hk) - halfWavePropagator ℂ (-t) (bandInverse hk)))
  rw [fourier_smul,fourier_sub]
  apply Lp.ext
  let u (s : ℝ) := halfWavePropagator ℂ s (bandInverse hk)
  filter_upwards [coeFn_fourier_waveSinPropagator t k,
    Lp.coeFn_smul (2 * Complex.I)⁻¹ (𝓕 (u t) - 𝓕 (u (-t))),Lp.coeFn_sub (𝓕 (u t)) (𝓕 (u (-t))),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol t (bandInverse hk),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (-t) (bandInverse hk),
    bandInverse_fourier hk,hk] with η hs hc hd hp hn he hη
  simp only [u,halfWavePropagator_def] at hc hd ⊢
  rw [hs,hc,Pi.smul_apply,hd,Pi.sub_apply,hp,hn,he]
  exact annular_sine_identity t η _ hη

theorem band_sine_point (hk : Located j 1 k) (t : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (waveSinPropagator ℂ t k) r volume ≤ (2 : ℝ≥0∞)⁻¹ *
      (eLpNorm (halfWavePropagator ℂ t (bandInverse hk)) r volume +
        eLpNorm (halfWavePropagator ℂ (-t) (bandInverse hk)) r volume) := by
  rw [band_sine_eq hk,eLpNorm_congr_ae (Lp.coeFn_smul _ _),eLpNorm_const_smul,
    eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  gcongr
  · simp [← ofReal_norm]
  · exact eLpNorm_sub_le hr

end Strauss.Ten
