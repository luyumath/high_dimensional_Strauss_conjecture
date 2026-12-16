module

public import Strauss.Ten.HomSymbol
public import Strauss.Ten.Vendor.TauCompat.Analysis.Fourier.HalfDilation

/-! The change of variables in 5.A9, including the exact unnormalized spatial rescaling. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti MeasureTheory.Measure

namespace Strauss.Ten
open Strauss.Free



def bandDilate (j : ℤ) : L2 10 ≃ₗᵢ[ℝ] L2 10 :=
  dilateLp volume 2 (dyad j) (dyad_pos j)

/-- The manuscript's h̃, without any normalization of its L² norm. -/
def spatialScale (j : ℤ) (f : L2 10) : L2 10 :=
  ((dyad j ^ 5 : ℝ) : ℂ) • bandDilate j f

theorem spatialScale_norm (j : ℤ) (f : L2 10) :
    ‖spatialScale j f‖ = dyad j ^ 5 * ‖f‖ := by
  rw [spatialScale,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (dyad_pos j).le _),LinearIsometryEquiv.norm_map]

theorem spatialScale_ae (j : ℤ) (f : L2 10) :
    spatialScale j f =ᵐ[volume] fun x ↦ f ((dyad j)⁻¹ • x) := by
  have hp := dyad_pos j
  filter_upwards [Lp.coeFn_smul ((dyad j ^ 5 : ℝ) : ℂ) (bandDilate j f),
    coeFn_dilateLp hp f] with x hs he
  rw [spatialScale,hs,Pi.smul_apply,bandDilate,he,smul_eq_mul,← Complex.real_smul,
    smul_smul,finrank_euclideanSpace_fin,ENNReal.toReal_ofNat,
    show ((10 : ℕ) : ℝ) / 2 = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hp.le,Real.rpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_smul]

theorem bandDilate_shell {j : ℤ} {f : L2 10} (hf : Located j 1 f) :
    ∀ᵐ η ∂volume, 𝓕 (bandDilate j f) η ≠ 0 → 1/2 ≤ ‖xi η‖ ∧ ‖xi η‖ ≤ 2 := by
  have hp := dyad_pos j
  rw [bandDilate,Lp.fourier_dilateLp]
  filter_upwards [coeFn_dilateLp (inv_pos.mpr hp) (𝓕 f),
    (quasiMeasurePreserving_smul volume hp.ne').ae hf] with η he hs
  intro hn
  have h : 𝓕 f (dyad j • η) ≠ 0 := fun h ↦ hn (by rw [he,inv_inv,h,smul_zero])
  have h' := shell_one.mp (hs h)
  rwa [xi,smul_comm (2 * Real.pi) (dyad j),inv_smul_smul₀ hp.ne'] at h'

theorem unit_halfWave {j : ℤ} {f : L2 10} (hf : Located j 1 f) (t : ℝ) :
    bandCut_valid.propagator t (bandDilate j f) = halfWavePropagator ℂ t (bandDilate j f) := by
  rw [bandCut_valid.propagator_phase,halfWavePropagator_def]
  congr 1
  apply (Lp.fourierTransformₗᵢ (Space 10) ℂ).injective
  apply Lp.ext
  filter_upwards [bandCut_valid.propagator_fourier 0 (bandDilate j f),bandDilate_shell hf]
    with η he hs
  change 𝓕 (bandCut_valid.propagator 0 (bandDilate j f)) η = 𝓕 (bandDilate j f) η
  rw [he,bandCut_valid.symbol_apply,phaseSymbol_zero,one_mul]
  rcases eq_or_ne (𝓕 (bandDilate j f) η) 0 with h|h
  · rw [h,mul_zero]
  rw [bandCut_one (hs h).1 (hs h).2,Complex.ofReal_one,one_mul]

theorem halfWave_scale {j : ℤ} {f : L2 10} (hf : Located j 1 f) (t : ℝ) :
    bandCut_valid.propagator (dyad j * t) (spatialScale j f) =
      spatialScale j (halfWavePropagator ℂ t f) := by
  rw [spatialScale,spatialScale,map_smul,unit_halfWave hf,bandDilate,
    halfWavePropagator_dilateLp,mul_div_cancel_left₀ t (dyad_pos j).ne']

theorem halfWave_scale_ae {j : ℤ} {f : L2 10} (hf : Located j 1 f) (t : ℝ) :
    halfWavePropagator ℂ t f =ᵐ[volume]
      fun x ↦ bandCut_valid.propagator (dyad j * t) (spatialScale j f) (dyad j • x) := by
  rw [halfWave_scale hf]
  have hp := dyad_pos j
  filter_upwards [(quasiMeasurePreserving_smul volume hp.ne').ae_eq_comp
    (spatialScale_ae j (halfWavePropagator ℂ t f))] with x hx
  simpa only [Function.comp_apply,inv_smul_smul₀ hp.ne'] using hx.symm

end Strauss.Ten
