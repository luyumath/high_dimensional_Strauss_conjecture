module

public import Strauss.Ten.Besov
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.TemperedDistribution.Bernstein
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.TemperedDistribution.Convolution
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import Strauss.Ten.Vendor.TauCeti.Analysis.Fourier.ChangeOfVariables
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.TemperedDistribution.FourierMultiplier

/-! Lemma 5.A1. Scaling the differentiated Schwartz kernel, including the exponent ∞. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Distribution Metric Set Module
open scoped LineDeriv ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {N : ℝ} {k : ℕ}

/-- Young with a Schwartz kernel, on the underlying tempered distributions. -/
theorem kernel_young {p q a : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (ha : 1 ≤ a)
    (hpqa : p⁻¹ + a⁻¹ = 1 + q⁻¹) (K : 𝓢(Space n, ℂ)) (f : SpatialLp n p) :
    ∃ g : SpatialLp n q,
      TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 K : 𝓢(Space n, ℂ))
        (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) ∧
      g =ᵐ[volume] (MeasureTheory.convolution (K : Space n → ℂ) (f : Space n → ℂ)
        (ContinuousLinearMap.lsmul ℂ ℂ) volume) ∧
      ‖g‖ ≤ (eLpNorm K a volume).toReal * ‖f‖ := by
  have h := TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq
    (𝓕 K) f ha hpqa
  rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h
  exact h

/-- Uniform bound for every block, also when p = ∞. -/
theorem exists_blockLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : SpatialLp n p) :
    ∃ g : SpatialLp n p, distribBlock j (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ kernelBound n * ‖f‖ := by
  obtain ⟨g, hg, _, hnorm⟩ := kernel_young (q := p) (a := 1) le_rfl
    (by rw [inv_one, add_comm]) (radialKernel.kernelLpBlockS j) f
  exact ⟨g, hg, hnorm.trans (mul_le_mul_of_nonneg_right (kernelL1_le n j) (norm_nonneg _))⟩

theorem eLpNorm_schwartzDilate (hN : 0 < N) (K : 𝓢(Space n, ℂ)) (a : ℝ≥0∞) :
    eLpNorm (Rd.schwartzDilate N hN.ne' K) a volume =
      ENNReal.ofReal (N ^ ((n : ℝ) - n / a.toReal)) * eLpNorm K a volume := by
  have h := TauCeti.eLpNorm_fourierInv_comp_inv_smul (𝓕 K : 𝓢(Space n, ℂ)) hN a
  have he : (fun η ↦ (𝓕 K : 𝓢(Space n, ℂ)) (N⁻¹ • η)) =
      (𝓕 (Rd.schwartzDilate N hN.ne' K) : 𝓢(Space n, ℂ)) :=
    funext fun η ↦ (Rd.fourier_schwartzDilate_apply hN K η).symm
  rw [he, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq, ← SchwartzMap.fourierInv_coe,
    fourierInv_fourier_eq, finrank_euclideanSpace_fin] at h
  exact h

theorem norm_deriv_kernel_scale (hN : 0 < N) (K : 𝓢(Space n, ℂ))
    (m : Fin k → Space n) (a : ℝ≥0∞) :
    (eLpNorm (∂^{m} (Rd.schwartzDilate N hN.ne' K) : 𝓢(Space n, ℂ)) a volume).toReal =
      N ^ ((n : ℝ) + (k : ℝ) - n / a.toReal) *
        (eLpNorm (∂^{m} K : 𝓢(Space n, ℂ)) a volume).toReal := by
  rw [Rd.iteratedLineDerivOp_schwartzDilate]
  change (eLpNorm ((N : ℂ) ^ k • (Rd.schwartzDilate N hN.ne' (∂^{m} K) : Space n → ℂ))
    a volume).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_schwartzDilate hN, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hN.le, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hN]
  congr 2
  ring

theorem deriv_kernel_multiplier (K : 𝓢(Space n, ℂ)) (m : Space n)
    (u : 𝓢'(Space n, ℂ)) :
    ∂_{m} (TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 K : 𝓢(Space n, ℂ)) u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (∂_{m} K) : 𝓢(Space n, ℂ)) u := by
  have hm : (fun η : Space n ↦ ((inner ℝ η m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hcoe : ⇑(𝓕 (∂_{m} K) : 𝓢(Space n, ℂ)) = (2 * Real.pi * Complex.I) •
      (⇑(𝓕 K : 𝓢(Space n, ℂ)) * fun η ↦ ((inner ℝ η m : ℝ) : ℂ)) := by
    ext η
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply (g := (inner ℝ · m)) (by fun_prop), mul_comm]
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (𝓕 K).hasTemperateGrowth hm, hcoe,
    TemperedDistribution.fourierMultiplierCLM_smul ((𝓕 K).hasTemperateGrowth.mul hm),
    smul_apply]

theorem iterated_deriv_kernel_multiplier (K : 𝓢(Space n, ℂ)) (m : Fin k → Space n)
    (u : 𝓢'(Space n, ℂ)) :
    ∂^{m} (TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 K : 𝓢(Space n, ℂ)) u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (∂^{m} K) : 𝓢(Space n, ℂ)) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, deriv_kernel_multiplier,
      LineDeriv.iteratedLineDerivOp_succ_left]

end Strauss.Ten
