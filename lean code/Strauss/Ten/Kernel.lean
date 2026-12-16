module

public import Strauss.Ten.Block
public import Strauss.Ten.Vendor.FunctionSpaces.Rd.TriebelLizorkin.LittlewoodPaleyFamilies

/-! The Fourier kernels in §5.1, as an admissible family on the dual η-space. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- A smooth compactly supported multiplier, including its value at the origin. -/
def pieceSymbol (j : ℕ) : 𝓢(Space n, ℂ) :=
  ((compact_piece j).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_piece j))

theorem pieceSymbol_apply (j : ℕ) (η : Space n) :
    pieceSymbol j η = (piece j η : ℂ) := rfl

/-- The radii in η are the radii in ξ divided by 2π. -/
def radialKernel : Rd.LPKernel (Space n) where
  kernel := 𝓕⁻ (pieceSymbol 0)
  a := 1 / (2 * Real.pi)
  b := 2 / (2 * Real.pi)
  a_pos := by positivity
  a_lt_b := div_lt_div_of_pos_right one_lt_two (by positivity)
  fourier_eq_one η h := by
    have hη : ‖xi η‖ ≤ 1 := by
      rw [norm_xi, mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).1 h
    rw [fourier_fourierInv_eq, pieceSymbol_apply, piece_zero, chi_one hη, Complex.ofReal_one]
  fourier_eq_zero η h := by
    have hη : 2 ≤ ‖xi η‖ := by
      rw [norm_xi, mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).1 h
    rw [fourier_fourierInv_eq, pieceSymbol_apply, piece_zero, chi_zero hη, Complex.ofReal_zero]

theorem fourier_radialKernel (η : Space n) :
    (𝓕 radialKernel.kernel : 𝓢(Space n, ℂ)) η = (chi (xi η) : ℂ) := by
  change (𝓕 (𝓕⁻ (pieceSymbol 0)) : 𝓢(Space n, ℂ)) η = _
  rw [fourier_fourierInv_eq, pieceSymbol_apply, piece_zero]

theorem fourier_kernelBlock (j : ℕ) :
    (𝓕 (radialKernel.kernelLpBlockS j) : 𝓢(Space n, ℂ)) = pieceSymbol j := by
  ext η
  cases j with
  | zero =>
    rw [Rd.LPKernel.fourier_kernelLpBlockS_zero, fourier_radialKernel, pieceSymbol_apply,
      piece_zero]
  | succ j =>
    rw [Rd.LPKernel.fourier_kernelLpBlockS_succ, fourier_radialKernel, fourier_radialKernel,
      pieceSymbol_apply, piece_succ, Complex.ofReal_sub]
    simp only [xi, smul_comm (2 * Real.pi)]

/-- The inhomogeneous block on tempered distributions. -/
def distribBlock (j : ℕ) : 𝓢'(Space n, ℂ) →L[ℂ] 𝓢'(Space n, ℂ) :=
  radialKernel.kernelDistribBlock j

theorem distribBlock_eq (j : ℕ) :
    distribBlock (n := n) j = TemperedDistribution.fourierMultiplierCLM ℂ
      (pieceSymbol j : 𝓢(Space n, ℂ)) := by
  rw [distribBlock, Rd.LPKernel.kernelDistribBlock, fourier_kernelBlock]

theorem distribBlock_two (j : ℕ) (f : L2 n) :
    distribBlock j (f : 𝓢'(Space n, ℂ)) = (blockTwo j f : 𝓢'(Space n, ℂ)) := by
  rw [distribBlock_eq]
  exact Rd.fourierMultiplierCLM_toTemperedDistribution_eq
    (pieceSymbol j).hasTemperateGrowth (fourier_blockTwo j f)

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- The realization on complex Lʳ for finite r. -/
def blockLp (hr : r ≠ ⊤) (j : ℕ) :
    Lp ℂ r (volume : Measure (Space n)) →L[ℂ] Lp ℂ r (volume : Measure (Space n)) :=
  Rd.convLp hr (radialKernel.kernelLpBlockS j).integrable

theorem distribBlock_lp (hr : r ≠ ⊤) (j : ℕ) (f : Lp ℂ r (volume : Measure (Space n))) :
    distribBlock j (f : 𝓢'(Space n, ℂ)) = (blockLp hr j f : 𝓢'(Space n, ℂ)) :=
  Rd.fourierMultiplierCLM_fourier_toLp_eq_conv hr (radialKernel.kernelLpBlockS j) f

theorem blockLp_two (j : ℕ) (f : L2 n) :
    blockLp ENNReal.ofNat_ne_top j f = blockTwo j f := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_lp, distribBlock_two]

/-- There are only two possible base kernels before dilation. -/
def kernelBound (n : ℕ) : ℝ :=
  max (eLpNorm ((radialKernel (n := n)).kernelBase 0) 1 volume).toReal
      (eLpNorm ((radialKernel (n := n)).kernelBase 1) 1 volume).toReal

theorem kernelBound_nonneg (n : ℕ) : 0 ≤ kernelBound n :=
  le_max_of_le_left ENNReal.toReal_nonneg

theorem kernelL1_le (n j : ℕ) :
    (eLpNorm ((radialKernel (n := n)).kernelLpBlockS j) 1 volume).toReal ≤ kernelBound n := by
  rw [Rd.LPKernel.coe_kernelLpBlockS, Rd.eLpNorm_dilate_one
    (radialKernel.kernelBase j).integrable (by positivity)]
  cases j with
  | zero => exact le_max_left _ _
  | succ j => exact le_max_right _ _

theorem norm_blockLp_le (hr : r ≠ ⊤) (j : ℕ) (f : Lp ℂ r (volume : Measure (Space n))) :
    ‖blockLp hr j f‖ ≤ kernelBound n * ‖f‖ :=
  (Rd.norm_convLp_le hr (radialKernel.kernelLpBlockS j).integrable f).trans
    (mul_le_mul_of_nonneg_right (kernelL1_le n j) (norm_nonneg _))
end Strauss.Ten
