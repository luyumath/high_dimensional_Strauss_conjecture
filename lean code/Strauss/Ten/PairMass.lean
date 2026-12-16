module

public import Strauss.Ten.IntegralPath

/-! The integrable density G of the finite-time uniqueness argument. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v w : TenPath p h₂ h₃}

def higherNorm (v : TenPath p h₂ h₃) (μ : Measure ℝ) :=
  eLpNorm (higherValue p h₂ h₃ ∘ v) (ENNReal.ofReal p) μ

def pairMass (v w : TenPath p h₂ h₃) (t : ℝ) :=
  ‖higherValue p h₂ h₃ (v t)‖ₑ ^ p + ‖higherValue p h₂ h₃ (w t)‖ₑ ^ p

theorem higherNorm_power (hv : InTenBesov p h₂ h₃ v μ) :
    higherNorm p h₂ h₃ v μ ^ p = ∫⁻ t, ‖higherValue p h₂ h₃ (v t)‖ₑ ^ p ∂μ := by
  have hm := higher_meas p h₂ h₃ hv.1
  have he := eLpNorm_rpow_eq_lintegral (timeExponent_pos p h₂).ne' ENNReal.ofReal_ne_top hm.eNorm
  rw [eLpNorm_eNorm _ hm,ENNReal.toReal_ofReal (zero_le_two.trans h₂)] at he
  exact he

theorem pairMass_integral (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ) :
    ∫⁻ t, pairMass p h₂ h₃ v w t ∂μ =
      higherNorm p h₂ h₃ v μ ^ p + higherNorm p h₂ h₃ w μ ^ p := by
  rw [higherNorm_power p h₂ h₃ hv,higherNorm_power p h₂ h₃ hw]
  exact lintegral_add_left' ((higher_meas p h₂ h₃ hv.1).eNorm.pow_const p)
    (fun t ↦ ‖higherValue p h₂ h₃ (w t)‖ₑ ^ p)

theorem pairMass_integrable (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ) :
    AEMeasurable (pairMass p h₂ h₃ v w) μ ∧ ∫⁻ t, pairMass p h₂ h₃ v w t ∂μ ≠ ⊤ := by
  refine ⟨((higher_meas p h₂ h₃ hv.1).eNorm.pow_const p).add
    ((higher_meas p h₂ h₃ hw.1).eNorm.pow_const p),?_⟩
  rw [pairMass_integral p h₂ h₃ hv hw]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (zero_le_two.trans h₂)
      (higher_time_mem p h₂ h₃ hv).2.eLpNorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (zero_le_two.trans h₂)
      (higher_time_mem p h₂ h₃ hw).2.eLpNorm_ne_top⟩

theorem pairMass_small {δ : ℝ} (hδ : 0 < δ)
    (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ)
    (hb : ∫⁻ t, pairMass p h₂ h₃ v w t ∂μ ≤ ENNReal.ofReal δ) :
    higherNorm p h₂ h₃ v μ ≤ ENNReal.ofReal (δ ^ (1/p)) ∧
    higherNorm p h₂ h₃ w μ ≤ ENNReal.ofReal (δ ^ (1/p)) := by
  have hp := two_pos.trans_le h₂
  rw [pairMass_integral p h₂ h₃ hv hw] at hb
  rw [one_div,← ENNReal.ofReal_rpow_of_nonneg hδ.le (inv_nonneg.mpr hp.le),
    ← ENNReal.rpow_le_rpow_iff hp,ENNReal.rpow_inv_rpow hp.ne',
    ← ENNReal.rpow_le_rpow_iff (x := higherNorm p h₂ h₃ w μ) hp,ENNReal.rpow_inv_rpow hp.ne']
  exact ⟨le_self_add.trans hb,le_add_self.trans hb⟩

end Strauss.Ten
