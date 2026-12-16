module

public import Strauss.Ten.TraceForcing

/-! Bochner integrability and the double integral bound on the time triangle of Lemma 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}
variable {F : ℝ → L2 n}

theorem closedTime_finite (a b : ℝ) : IsFiniteMeasure (closedTime a b) := by
  unfold closedTime
  infer_instance

theorem closedTime_length (ht : 0 ≤ t) : (closedTime 0 t).real univ = t := by
  rw [closedTime,Measure.real_def,Measure.restrict_apply_univ,
    ← Measure.real_def,Real.volume_real_Icc_of_le ht,sub_zero]

theorem triangle_meas (hF : Integrable F (closedTime 0 T)) :
    AEStronglyMeasurable (Function.uncurry (delayed cosOp F))
      ((closedTime 0 T).prod (closedTime 0 T)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (z.1-z.2,F z.2))
      ((closedTime 0 T).prod (closedTime 0 T)) :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk
      hF.aestronglyMeasurable.comp_snd
  have h := (continuous_cosOp.comp_aestronglyMeasurable hm).indicator
    (measurableSet_le measurable_snd measurable_fst)
  apply h.congr
  filter_upwards with z
  simp only [indicator_apply,mem_ofPred_eq,Function.uncurry,delayed]

theorem triangle_bound (F : ℝ → L2 n) (z : ℝ × ℝ) :
    ‖Function.uncurry (delayed cosOp F) z‖ ≤ ‖F z.2‖ := by
  simp only [Function.uncurry,delayed]
  split
  · exact ((cosOp (z.1-z.2)).le_of_opNorm_le (cosOp_bound _) _).trans_eq (one_mul _)
  · exact norm_zero.trans_le (norm_nonneg _)

theorem triangle_integrable (hF : Integrable F (closedTime 0 T)) :
    Integrable (Function.uncurry (delayed cosOp F)) ((closedTime 0 T).prod (closedTime 0 T)) := by
  let _ := closedTime_finite 0 T
  exact (hF.norm.comp_snd (closedTime 0 T)).mono' (triangle_meas hF)
    (.of_forall (triangle_bound F))

theorem triangle_norm (hT : 0 ≤ T) (hF : Integrable F (closedTime 0 T)) :
    (∫ z, ‖Function.uncurry (delayed cosOp F) z‖ ∂(closedTime 0 T).prod (closedTime 0 T)) ≤
      T * ∫ τ, ‖F τ‖ ∂closedTime 0 T := by
  let _ := closedTime_finite 0 T
  refine (integral_mono_ae (triangle_integrable hF).norm (hF.norm.comp_snd (closedTime 0 T))
    (.of_forall (triangle_bound F))).trans_eq ?_
  rw [integral_fun_snd (fun τ ↦ ‖F τ‖),closedTime_length hT,smul_eq_mul]

end Strauss.Ten
