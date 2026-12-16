module

public import Strauss.Ten.TimeKernel
public import Strauss.Ten.Vendor.TauCompat.Analysis.Convolution.Young

/-! Young's inequality on the time line for the interpolated kernel. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem time_two_le (h : 2 ≤ p) : 2 ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

theorem time_young_indices {a b : ℝ≥0∞} [a.HolderConjugate b] :
    (a / 2)⁻¹ + b⁻¹ = 1 + a⁻¹ := by
  rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
    div_eq_mul_inv,two_mul,add_assoc,ENNReal.HolderConjugate.inv_add_inv_eq_one,add_comm]

theorem time_young {q : ℝ≥0∞} [(ENNReal.ofReal p).HolderConjugate q]
    {G : ℝ → ℝ≥0∞} (hG : AEMeasurable G volume) :
    eLpNorm (fun t ↦ ∫⁻ τ, ‖timeKernel p h₂ h₃ (t-τ)‖ₑ * G τ) (ENNReal.ofReal p) volume ≤
      eLpNorm (timeKernel p h₂ h₃) (ENNReal.ofReal p / 2) volume * eLpNorm G q volume := by
  have h : 1 ≤ ENNReal.ofReal p / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
    exact time_two_le p h₂
  have hK := (continuous_timeKernel p h₂ h₃).aestronglyMeasurable (μ := volume)
  have ht := eLpNorm_lconvolution_le h (ENNReal.HolderConjugate.one_le q (ENNReal.ofReal p))
    time_young_indices hK.eNorm hG
  rw [eLpNorm_eNorm _ hK, lconvolution_comm] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  funext t
  rw [lconvolution_def]
  exact lintegral_congr fun τ ↦ by rw [sub_eq_add_neg,add_comm t,mul_comm]

end Strauss.Ten
