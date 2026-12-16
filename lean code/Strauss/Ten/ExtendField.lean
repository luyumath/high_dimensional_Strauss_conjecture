module

public import Strauss.Ten.ReverseMeasure

/-! Pasting two real representatives and splitting the full-line weak integral at zero. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {ψ φ u w : ℝ × Space 10 → ℝ} {f g : Space 10 → ℝ} {p ε : ℝ}

def extendField (u w : ℝ × Space 10 → ℝ) (z : ℝ × Space 10) : ℝ :=
  if 0 ≤ z.1 then u z else w (reflectTime z)

theorem extendField_meas (hu : Measurable u) (hw : Measurable w) :
    Measurable (extendField u w) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hu
    (hw.comp reflectTime_smooth.continuous.measurable)

theorem extendField_future {z : ℝ × Space 10} (h : 0 ≤ z.1) :
    extendField u w z = u z := ite_eq_left h

theorem extendField_past {z : ℝ × Space 10} (h : z.1 < 0) :
    extendField u w z = w (reflectTime z) := ite_eq_right h.not_ge

theorem weakTerm_future :
    weakTerm p (extendField u w) ψ =ᵐ[spaceTimeMeasure 10] weakTerm p u ψ := by
  filter_upwards [future_nonneg] with z hz
  rw [weakTerm,weakTerm,extendField_future hz]

theorem weakTerm_past :
    weakTerm p (extendField u w) ψ =ᵐ[pastMeasure] weakTerm p w (reverseTest ψ) ∘ reflectTime := by
  filter_upwards [past_neg] with z hz
  rw [Function.comp_apply,weakTerm,weakTerm,extendField_past hz,testBox_reverse]
  simp only [reverseTest,Function.comp_apply,reflectTime_involutive z]

theorem extendField_split (hu : Integrable (weakTerm p u ψ) (spaceTimeMeasure 10))
    (hw : Integrable (weakTerm p w (reverseTest ψ)) (spaceTimeMeasure 10)) :
    Integrable (weakTerm p (extendField u w) ψ) volume ∧
    (∫ z, weakTerm p (extendField u w) ψ z) =
      (∫ z, weakTerm p u ψ z ∂spaceTimeMeasure 10) +
      ∫ z, weakTerm p w (reverseTest ψ) z ∂spaceTimeMeasure 10 := by
  have hp := hu.congr (weakTerm_future (w := w)).symm
  have hn := ((reflectTime_preserving.integrable_comp hw.aestronglyMeasurable).mpr hw).congr
    (weakTerm_past (u := u)).symm
  rw [← time_measure_split]
  refine ⟨hp.add_measure hn,?_⟩
  rw [integral_add_measure hp hn,integral_congr_ae weakTerm_future,
    integral_congr_ae weakTerm_past]
  exact congrArg _ (integral_reflectTime _)

end Strauss.Ten
