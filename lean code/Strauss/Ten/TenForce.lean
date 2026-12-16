module

public import Strauss.Ten.PathForce
public import Strauss.Ten.TimePower

/-! The inhomogeneity in L¹(I;Hˢ), with a constant independent of the time interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


theorem force_integral :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (μ : Measure ℝ) (v : TenPath p h₂ h₃),
      InTenBesov p h₂ h₃ v μ → realPath v μ →
      timeHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ≤
        B * (∫⁻ t, higherSize p h₂ h₃ (v t) ^ (p-1) * spaceSize p h₂ h₃ (v t) ∂μ) := by
  obtain ⟨B,hB,h⟩ := pointForce_bound p h₂ h₃
  refine ⟨B,hB,fun μ v hv hr ↦ ?_⟩
  rw [timeHs,eLpNorm_one_eq_lintegral_eNorm
    (measurable_time_hs (pathForce_meas p h₂ h₃ hv.1) _).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ hB]
  refine lintegral_mono_ae ?_
  filter_upwards [ten_ae_point p h₂ h₃ hv,hr] with t ht ht'
  rw [eNorm_eq_self]
  exact (h (v t) ht' ht).2

theorem tenForce :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (μ : Measure ℝ) (v : TenPath p h₂ h₃),
      InTenBesov p h₂ h₃ v μ → realPath v μ →
      IntegrableHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ∧
      timeHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ≤
        ENNReal.ofReal C₁ * pathSize p h₂ h₃ v μ ^ p := by
  obtain ⟨B,hB,hb⟩ := force_integral p h₂ h₃
  obtain ⟨A,hA,ha⟩ := power_product_integral p h₂ h₃
  let C := (B*A).toReal + 1
  have hc : B*A ≤ ENNReal.ofReal C := by
    exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hB hA)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨C,add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one,fun μ v hv hr ↦ ?_⟩
  have h := (hb μ v hv hr).trans (mul_le_mul_right (ha μ v hv) B)
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_left hc _)
  refine ⟨(integrableHs_iff (ten_s_pos p h₂ h₃).le).mpr ⟨pathForce_meas p h₂ h₃ hv.1,?_⟩,h'⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (two_pos.trans_le h₂).le hv.2)) h'

end Strauss.Ten
