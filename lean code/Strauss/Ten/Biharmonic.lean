module

public import Strauss.Ten.Annulus

/-! Angular Fourier symbol of the biharmonic operator and its inverse on each positive band. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open TemperedDistribution
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def lapSymbol (η : Space n) : ℂ := ((-(‖xi η‖ ^ 2) : ℝ) : ℂ)

theorem lapSymbol_eq :
    (lapSymbol (n := n)) = ((-((2 * Real.pi)^2) : ℝ) : ℂ) •
      (fun η : Space n ↦ ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  funext η
  rw [lapSymbol, norm_xi, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  ring

theorem lapSymbol_temperate : (lapSymbol (n := n)).HasTemperateGrowth := by
  rw [lapSymbol_eq]
  fun_prop

theorem laplacian_angular (u : 𝓢'(Space n, ℂ)) :
    Δ u = fourierMultiplierCLM ℂ lapSymbol u := by
  rw [laplacian_eq_fourierMultiplierCLM, lapSymbol_eq,
    fourierMultiplierCLM_smul (by fun_prop), smul_apply, Complex.coe_smul]

theorem biharmonic_angular (u : 𝓢'(Space n, ℂ)) :
    Δ (Δ u) = fourierMultiplierCLM ℂ (lapSymbol * lapSymbol) u := by
  rw [laplacian_angular, laplacian_angular,
    fourierMultiplierCLM_fourierMultiplierCLM_apply lapSymbol_temperate lapSymbol_temperate]

theorem dyadic_neg_four (k : ℕ) : dyadic (-4) k = (((2:ℝ)^k)^4)⁻¹ := by
  rw [dyadic_neg, dyadic_eq, show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem annulus_symbol_identity (j : ℕ) :
    (pieceSymbol (j+1) : Space n → ℂ) =
    (dyadic (-4) (j+1) : ℂ) • ((lapSymbol * lapSymbol) *
      ⇑(𝓕 (annulusKernel j) : 𝓢(Space n, ℂ))) := by
  funext η
  rw [Pi.smul_apply, Pi.mul_apply, Pi.mul_apply, pieceSymbol_apply, smul_eq_mul,
    lapSymbol, fourier_annulusKernel, dyadic_neg_four,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  by_cases h : ‖xi η‖ = 0
  · rw [piece_zero_low (h.trans_le (by positivity))]
    simp
  congr 1
  field_simp

theorem block_from_biharmonic (j : ℕ) (u : 𝓢'(Space n, ℂ)) :
    distribBlock (j+1) u = (dyadic (-4) (j+1) : ℂ) •
      fourierMultiplierCLM ℂ (𝓕 (annulusKernel j) : 𝓢(Space n, ℂ)) (Δ (Δ u)) := by
  have hd := (lapSymbol_temperate (n := n)).mul lapSymbol_temperate
  have hk := (𝓕 (annulusKernel j) : 𝓢(Space n, ℂ)).hasTemperateGrowth
  rw [distribBlock_eq, annulus_symbol_identity, fourierMultiplierCLM_smul (hd.mul hk),
    smul_apply, biharmonic_angular, fourierMultiplierCLM_fourierMultiplierCLM_apply hd hk]


variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

def annulusBound (n : ℕ) : ℝ :=
  (eLpNorm (⇑(𝓕⁻ annulusSymbol : 𝓢(Space n, ℂ))) 1 volume).toReal

theorem annulusBound_nonneg (n : ℕ) : 0 ≤ annulusBound n := ENNReal.toReal_nonneg

theorem blockLp_biharmonic (ht : r ≠ ⊤) (j : ℕ) {f g : SpatialLp n r}
    (hg : Δ (Δ (f : 𝓢'(Space n, ℂ))) = (g : 𝓢'(Space n, ℂ))) :
    blockLp ht (j+1) f = (dyadic (-4) (j+1) : ℂ) •
      Rd.convLp ht (annulusKernel j).integrable g := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_lp, block_from_biharmonic, hg,
    Rd.fourierMultiplierCLM_fourier_toLp_eq_conv ht, Lp.toTemperedDistribution_smul]

theorem norm_blockLp_biharmonic (ht : r ≠ ⊤) (j : ℕ) {f g : SpatialLp n r}
    (hg : Δ (Δ (f : 𝓢'(Space n, ℂ))) = (g : 𝓢'(Space n, ℂ))) :
    ‖blockLp ht (j+1) f‖ ≤ annulusBound n * dyadic (-4) (j+1) * ‖g‖ := by
  rw [blockLp_biharmonic ht j hg, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (dyadic_pos _ _).le, mul_comm (annulusBound n), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (dyadic_pos _ _).le
  have h := Rd.norm_convLp_le ht (annulusKernel j).integrable g
  rw [annulusKernel_L1] at h
  exact h

end Strauss.Ten
