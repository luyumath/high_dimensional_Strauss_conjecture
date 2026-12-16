module

public import Strauss.Ten.PowerCylinder

/-! Hölder on a bounded time-space cylinder gives both integrability requirements of §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric

namespace Strauss.Ten
open Strauss.Free

variable {p : ℝ} {u : ℝ × Space 10 → ℝ} {U F : ℝ → L2 10}

def cylinderMeasure (T R : ℝ) : Measure (ℝ × Space 10) :=
  (closedTime 0 T).prod (volume.restrict (closedBall (0 : Space 10) R))

theorem cylinderMeasure_eq (T R : ℝ) :
    cylinderMeasure T R =
    (volume : Measure (ℝ × Space 10)).restrict (Icc 0 T ×ˢ closedBall (0 : Space 10) R) :=
  Measure.prod_restrict _ _

theorem cylinder_lp {T R : ℝ} (hp : 1 ≤ p) (hu : Measurable u)
    (hc : cylinderMass p u T R < ⊤) :
    MemLp u (ENNReal.ofReal p) (cylinderMeasure T R) ∧
    Integrable u (cylinderMeasure T R) ∧
    Integrable (fun z ↦ absPower p (u z)) (cylinderMeasure T R) := by
  have hp' := zero_lt_one.trans_le hp
  have hp0 := (ENNReal.ofReal_pos.mpr hp').ne'
  have hf : IsFiniteMeasure (closedTime 0 T) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hg : IsFiniteMeasure (volume.restrict (closedBall (0 : Space 10) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : IsFiniteMeasure (cylinderMeasure T R) := by unfold cylinderMeasure; infer_instance
  have hm : MemLp u (ENNReal.ofReal p) (cylinderMeasure T R) := by
    rw [memLp_iff,eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp'.le]
    unfold cylinderMeasure
    rw [lintegral_prod _ (hu.eNorm.pow_const p).aemeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hc.ne
  refine ⟨hm,hm.integrable (ENNReal.one_le_ofReal.mpr hp),?_⟩
  simpa only [ENNReal.toReal_ofReal hp'.le,Real.norm_eq_abs,absPower] using
    hm.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

end Strauss.Ten
