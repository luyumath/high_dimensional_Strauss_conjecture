module

public import Strauss.Ten.ReverseTest

/-! Reflection preserves the product measure and the zero time slice has zero mass. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

def pastMeasure : Measure (ℝ × Space 10) :=
  (volume.restrict (Iic (0:ℝ))).prod volume

theorem reflectTime_embedding : MeasurableEmbedding reflectTime :=
  ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl (Space 10))).measurableEmbedding

theorem reflectTime_preserving :
    MeasurePreserving reflectTime pastMeasure (spaceTimeMeasure 10) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Ici (a := (0:ℝ)))
  have he : Neg.neg ⁻¹' Ici (0:ℝ) = Iic 0 := by ext t; simp
  rw [he] at h
  exact h.prod (MeasurePreserving.id (volume : Measure (Space 10)))

theorem future_nonneg : ∀ᵐ z ∂spaceTimeMeasure 10, 0 ≤ z.1 := by
  have h : ∀ᵐ t ∂timeMeasure, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem past_neg : ∀ᵐ z ∂pastMeasure, z.1 < 0 := by
  have h : ∀ᵐ t ∂(volume.restrict (Iic (0:ℝ))), t < 0 := by
    rw [← restrict_Iio_eq_restrict_Iic]
    exact ae_restrict_mem measurableSet_Iio
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem time_measure_split :
    spaceTimeMeasure 10 + pastMeasure = (volume : Measure (ℝ × Space 10)) := by
  have h : (volume : Measure ℝ).restrict (Ici 0) + volume.restrict (Iic 0) = volume := by
    rw [← restrict_Iio_eq_restrict_Iic,← compl_Ici,Measure.restrict_add_restrict_compl
      measurableSet_Ici]
  unfold spaceTimeMeasure pastMeasure timeMeasure time
  rw [← Measure.add_prod,h]
  rfl

theorem integral_reflectTime (G : ℝ × Space 10 → ℝ) :
    (∫ z, G (reflectTime z) ∂pastMeasure) = ∫ z, G z ∂spaceTimeMeasure 10 :=
  reflectTime_preserving.integral_comp reflectTime_embedding G

end Strauss.Ten
