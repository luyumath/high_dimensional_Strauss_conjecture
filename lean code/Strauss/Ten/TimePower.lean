module

public import Strauss.Ten.TimeEmbed

/-! Integrate the two distinct Besov factors in the proof of (tenforce). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v : TenPath p h₂ h₃}

theorem pathSize_pow (hv : AEStronglyMeasurable v μ) :
    pathSize p h₂ h₃ v μ ^ p = ∫⁻ t, spaceSize p h₂ h₃ (v t) ^ p ∂μ := by
  have h := eLpNorm_rpow_eq_lintegral (timeExponent_pos p h₂).ne' ENNReal.ofReal_ne_top
    (aemeasurable_lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) hv)
  rw [ENNReal.toReal_ofReal (two_pos.trans_le h₂).le] at h
  exact h

theorem power_product_integral :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (μ : Measure ℝ) (v : TenPath p h₂ h₃),
      InTenBesov p h₂ h₃ v μ →
      (∫⁻ t, higherSize p h₂ h₃ (v t) ^ (p-1) * spaceSize p h₂ h₃ (v t) ∂μ) ≤
        A * pathSize p h₂ h₃ v μ ^ p := by
  obtain ⟨C,_,h⟩ := higher_bounds p h₂ h₃
  have hp : 0 ≤ p-1 := by linarith
  have hn : ENNReal.ofReal C ^ (p-1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  refine ⟨_,hn,fun μ v hv ↦ ?_⟩
  rw [pathSize_pow p h₂ h₃ hv.1, ← lintegral_const_mul' _ _ hn]
  refine lintegral_mono_ae ?_
  filter_upwards [ten_ae_point p h₂ h₃ hv] with t ht
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow (h _ ht).2.1 hp) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp,mul_assoc]
  exact congrArg (fun z ↦ ENNReal.ofReal C ^ (p-1) * z) (by
    simpa only [sub_add_cancel,ENNReal.rpow_one] using
      (ENNReal.rpow_add_of_nonneg (x := spaceSize p h₂ h₃ (v t)) (p-1) 1 hp zero_le_one).symm)

end Strauss.Ten
