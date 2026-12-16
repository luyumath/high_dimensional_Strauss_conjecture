module

public import Strauss.Ten.ReverseLine

/-! Strong reconstruction with the angular cutoff, by convolution with the approximate identity. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

theorem integral_radialKernel : (∫ x : Space n, (radialKernel.kernel x)) = 1 := by
  have h := fourier_radialKernel (0 : Space n)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  rw [h, chi_one (by simp [xi]), Complex.ofReal_one]

def radialApprox (j : ℕ) : 𝓢(Space n, ℂ) :=
  Rd.schwartzDilate (2 ^ j) (pow_ne_zero j two_ne_zero) radialKernel.kernel

theorem fourier_radialApprox (J : ℕ) :
    ⇑(𝓕 (radialApprox (n := n) J) : 𝓢(Space n, ℂ)) =
      fun η ↦ ∑ j ∈ Finset.range (J+1), (𝓕 (radialKernel.kernelLpBlockS j) : 𝓢(Space n, ℂ)) η := by
  funext η
  rw [radialApprox, Rd.fourier_schwartzDilate_apply (by positivity),
    Rd.LPKernel.sum_range_fourier_kernelLpBlockS]

theorem sum_distribBlock_radial (J : ℕ) (u : 𝓢'(Space n, ℂ)) :
    ∑ j ∈ Finset.range (J+1), distribBlock j u =
      TemperedDistribution.fourierMultiplierCLM ℂ (𝓕 (radialApprox J) : 𝓢(Space n, ℂ)) u := by
  rw [fourier_radialApprox, TemperedDistribution.fourierMultiplierCLM_sum ℂ
    (fun j _ ↦ (𝓕 (radialKernel.kernelLpBlockS j)).hasTemperateGrowth)]
  simp only [FunLike.coe_sum, Finset.sum_apply, distribBlock, Rd.LPKernel.kernelDistribBlock]

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem sum_blockLp_radial (ht : r ≠ ⊤) (J : ℕ) (f : SpatialLp n r) :
    ∑ j ∈ Finset.range (J+1), blockLp ht j f = Rd.convLp ht (radialApprox J).integrable f := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [Lp.toTemperedDistribution_sum]
  simp_rw [← distribBlock_lp]
  rw [sum_distribBlock_radial, Rd.fourierMultiplierCLM_fourier_toLp_eq_conv ht]

theorem tendsto_sum_blockLp (ht : r ≠ ⊤) (f : SpatialLp n r) :
    Tendsto (fun J ↦ ∑ j ∈ Finset.range J, blockLp ht j f) atTop (𝓝 f) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [sum_blockLp_radial ht]
  have h := Rd.tendsto_convLp_dilate ht radialKernel.kernel.integrable integral_radialKernel
    (c := fun j : ℕ ↦ (2 : ℝ) ^ j) (fun j ↦ pow_ne_zero j two_ne_zero)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) f
  exact h

theorem tendsto_sum_smooth_lp (ht : r ≠ ⊤) (v : 𝓢(Space n, ℂ)) :
    Tendsto (fun J ↦ ∑ j ∈ Finset.range J, (smoothBlock j v).toLp r) atTop (𝓝 (v.toLp r)) := by
  simp_rw [smoothBlock_lp ht]
  exact tendsto_sum_blockLp ht _

end Strauss.Ten
