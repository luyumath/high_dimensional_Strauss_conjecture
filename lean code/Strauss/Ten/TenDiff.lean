module

public import Strauss.Ten.TimeHolder
public import Strauss.Ten.ForceDiff
public import Strauss.Ten.TenForce

/-! The source difference in L¹(I;L²), measured in the lower norm on the input difference. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


theorem force_sub_holder {v w : TenPath p h₂ h₃}
    (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ) :
    eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 μ ≤ ENNReal.ofReal p *
      ((eLpNorm (higherValue p h₂ h₃ ∘ v) (ENNReal.ofReal p) μ +
        eLpNorm (higherValue p h₂ h₃ ∘ w) (ENNReal.ofReal p) μ) ^ (p-1) *
          eLpNorm (v-w) (ENNReal.ofReal p) μ) :=
  (force_sub_integral p h₂ h₃ hv hw).trans (mul_le_mul_right
    (time_holder p h₂ (higher_meas p h₂ h₃ hv.1) (higher_meas p h₂ h₃ hw.1)
      (hv.1.sub hw.1)) _)

theorem tenDiff :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (μ : Measure ℝ) (v w : TenPath p h₂ h₃),
      InTenBesov p h₂ h₃ v μ → InTenBesov p h₂ h₃ w μ →
      eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 μ ≤
        ENNReal.ofReal C₂ * (pathSize p h₂ h₃ v μ + pathSize p h₂ h₃ w μ) ^ (p-1) *
          eLpNorm (v-w) (ENNReal.ofReal p) μ := by
  obtain ⟨A,hA,h⟩ := time_embed p h₂ h₃
  have hp := two_pos.trans_le h₂
  have hm := sub_nonneg.mpr (one_le_two.trans h₂)
  refine ⟨p * A ^ (p-1),mul_pos hp (Real.rpow_pos_of_pos hA _),fun μ v w hv hw ↦ ?_⟩
  have he := add_le_add (h μ v hv).2 (h μ w hw).2
  rw [← mul_add] at he
  refine (force_sub_holder p h₂ h₃ hv hw).trans ?_
  rw [ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_rpow_of_nonneg hA.le hm,
    mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal A ^ (p-1)),
    ← ENNReal.mul_rpow_of_nonneg _ _ hm]
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow he hm) _) _

end Strauss.Ten
