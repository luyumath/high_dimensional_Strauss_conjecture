module

public import Strauss.Ten.HalfBound
public import Strauss.Ten.Duhamel

/-! The inverse derivative on a single annulus in 5.A9. No inverse is applied to a low-frequency ball. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free



variable {j : ℤ} {k : L2 10}

theorem annulus_inv_point {η : Space 10} (h : η ∈ shell j 1) :
    ‖xi η‖⁻¹ ≤ 2 * (dyad j)⁻¹ := by
  have hp := dyad_pos (j - 1)
  have he := one_div_le_one_div_of_le hp h.1
  rw [one_div,one_div,dyad_sub,show dyad 1 = 2 by norm_num [dyad],inv_div,div_eq_mul_inv] at he
  exact he

theorem annulus_inv_bound (hk : Located j 1 k) :
    ∀ᵐ η ∂volume, ‖‖xi η‖⁻¹ • (𝓕 k : L2 10) η‖ ≤
      (2 * (dyad j)⁻¹) * ‖(𝓕 k : L2 10) η‖ := by
  filter_upwards [hk] with η hη
  rcases eq_or_ne (𝓕 k η) 0 with hz|hz
  · simp [hz]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖xi η‖⁻¹)]
  exact mul_le_mul_of_nonneg_right (annulus_inv_point (hη hz)) (norm_nonneg _)

theorem annulus_inv_mem (hk : Located j 1 k) :
    MemLp (fun η ↦ ‖xi η‖⁻¹ • (𝓕 k : L2 10) η) 2 volume :=
  (Lp.memLp (𝓕 k)).of_le_mul
    (continuous_norm_xi.measurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    (annulus_inv_bound hk)

def bandInverse (hk : Located j 1 k) : L2 10 :=
  𝓕⁻ ((annulus_inv_mem hk).toLp _)

theorem bandInverse_fourier (hk : Located j 1 k) :
    𝓕 (bandInverse hk) =ᵐ[volume] fun η ↦ ‖xi η‖⁻¹ • (𝓕 k : L2 10) η := by
  rw [bandInverse,fourier_fourierInv_eq]
  exact (annulus_inv_mem hk).coeFn_toLp

theorem bandInverse_located (hk : Located j 1 k) : Located j 1 (bandInverse hk) := by
  filter_upwards [hk,bandInverse_fourier hk] with η hη he
  exact fun h ↦ hη (fun hz ↦ h (by rw [he,hz,smul_zero]))

theorem bandInverse_norm (hk : Located j 1 k) :
    ‖bandInverse hk‖ ≤ 2 * (dyad j)⁻¹ * ‖k‖ := by
  rw [← Lp.norm_fourier_eq (bandInverse hk),← Lp.norm_fourier_eq k]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bandInverse_fourier hk,annulus_inv_bound hk] with η hη h
  rwa [hη]

theorem bandInverse_scaled (hk : Located j 1 k) :
    ENNReal.ofReal (dyad j) * ‖bandInverse hk‖ₑ ≤ 2 * ‖k‖ₑ := by
  have hp := dyad_pos j
  have h := mul_le_mul_of_nonneg_left (bandInverse_norm hk) hp.le
  rw [← mul_assoc,mul_left_comm (dyad j),mul_inv_cancel₀ hp.ne',mul_one] at h
  simpa only [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,ofReal_norm] using ENNReal.ofReal_le_ofReal h

end Strauss.Ten
