module

public import Strauss.Ten.TimePairing

/-! Error estimates for the source and both Duhamel traces in the passage to the limit. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ}
variable {F G : ℝ → L2 n} {S : ℕ → ℝ → L2 n}

theorem source_l1_bound (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T)) :
    (∫ t, ‖F t‖ ∂closedTime 0 T) ≤ (timeHs σ F (closedTime 0 T)).toReal := by
  rw [timeHs_real hF]
  refine integral_mono_ae (integrable_of_integrableHs hσ hF).norm hF.2.norm ?_
  filter_upwards [hF.1] with t ht
  exact (norm_le_hsNorm hσ ht).trans_eq (hsValue_norm ht).symm

theorem interval_of_closed (hF : Integrable F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable F volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hF.mono_measure (closedTime_mono le_rfl ht.2))

theorem cos_interval (hF : Integrable F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ waveCosPropagator ℂ (t-τ) (F τ)) volume 0 t :=
  opInterval_integrable continuous_waveCosPropagator_uncurry
    (fun r _ ↦ norm_waveCosPropagator_le r) hF ht

theorem duhamelVelocity_sub (hF : Integrable F (closedTime 0 T))
    (hG : Integrable G (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    duhamelVelocity F t - duhamelVelocity G t = duhamelVelocity (F-G) t := by
  simp_rw [duhamelVelocity_eq,Pi.sub_apply,map_sub]
  exact (intervalIntegral.integral_sub (cos_interval hF ht) (cos_interval hG ht)).symm

theorem trace_difference (hσ : 0 ≤ σ)
    (hF : IntegrableHs σ F (closedTime 0 T)) (hG : IntegrableHs σ G (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    ‖duhamel F t - duhamel G t‖ + ‖duhamelVelocity F t - duhamelVelocity G t‖ ≤
      (gainBound T + 1) * (timeHs σ (F-G) (closedTime 0 T)).toReal := by
  have hf := integrable_of_integrableHs hσ hF
  have hg := integrable_of_integrableHs hσ hG
  rw [duhamel_sub (interval_of_closed hf ht) (interval_of_closed hg ht),
    duhamelVelocity_sub hf hg ht]
  exact duhamel_l2_bound hσ (hF.sub hG) ht

theorem duhamel_time_integrable (hT : 0 ≤ T) (hF : Integrable F (closedTime 0 T)) :
    Integrable (duhamel F) (closedTime 0 T) :=
  (continuousOn_duhamel hT hF).integrableOn_Icc

theorem trace_l1_difference (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T)) (hG : IntegrableHs σ G (closedTime 0 T)) :
    (∫ t, ‖(duhamel F - duhamel G) t‖ ∂closedTime 0 T) ≤
      T * ((gainBound T + 1) * (timeHs σ (F-G) (closedTime 0 T)).toReal) := by
  have hf := duhamel_time_integrable hT (integrable_of_integrableHs hσ hF)
  have hg := duhamel_time_integrable hT (integrable_of_integrableHs hσ hG)
  let _ := closedTime_finite 0 T
  refine (integral_mono_ae (hf.sub hg).norm (integrable_const _)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (trace_difference hσ hF hG ht))).trans_eq ?_
  rw [integral_const,closedTime_length hT,smul_eq_mul]

end Strauss.Ten
