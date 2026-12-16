module

public import Strauss.Ten.PhysicalTrace

/-! Both norms in §5.3(3), with the upper integration limit retained. -/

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

theorem timeHs_real {μ : Measure ℝ} (hF : IntegrableHs σ F μ) :
    (timeHs σ F μ).toReal = ∫ τ, ‖hsValue σ (F τ)‖ ∂μ := by
  rw [timeHs_eq hF.1 hF.2.aestronglyMeasurable,toReal_eLpNorm,
    lpNorm_one_eq_integral_norm hF.2.aestronglyMeasurable]

theorem integral_hsValue_norm (hF : IntegrableHs σ F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ τ in (0:ℝ)..t, ‖hsValue σ (F τ)‖) = ∫ τ in (0:ℝ)..t, hsNorm σ (F τ) := by
  rw [interval_eq_closed _ ht.1,interval_eq_closed _ ht.1]
  exact integral_congr_ae ((integrableHs_mono hF (closedTime_mono le_rfl ht.2)).1.mono
    fun _ h ↦ hsValue_norm h)

theorem integral_hsNorm_le (hF : IntegrableHs σ F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ τ in (0:ℝ)..t, hsNorm σ (F τ)) ≤ (timeHs σ F (closedTime 0 T)).toReal := by
  rw [← integral_hsValue_norm hF ht,interval_eq_closed _ ht.1,timeHs_real hF]
  exact setIntegral_mono_set hF.2.norm (.of_forall fun _ ↦ norm_nonneg _)
    (.of_forall fun _ h ↦ Icc_subset_Icc_right ht.2 h)

theorem duhamel_trace_bound (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    hsNorm (σ+1) (duhamel F t) + hsNorm σ (duhamelVelocity F t) ≤
      (gainBound T + 1) * ∫ τ in (0:ℝ)..t, hsNorm σ (F τ) := by
  obtain ⟨hm,he⟩ := duhamel_gain hσ hF ht
  obtain ⟨hm',he'⟩ := duhamelVelocity_hs hσ hF ht
  rw [← hsValue_norm hm,← hsValue_norm hm',he,he',add_mul,← integral_hsValue_norm hF ht]
  exact add_le_add (opIntegral_bound gain_bound_on hF.2 ht)
    (opIntegral_bound cos_bound_on hF.2 ht)

theorem duhamel_l2_bound (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    ‖duhamel F t‖ + ‖duhamelVelocity F t‖ ≤
      (gainBound T + 1) * (timeHs σ F (closedTime 0 T)).toReal := by
  refine (add_le_add (norm_le_hsNorm (add_nonneg hσ zero_le_one) (duhamel_gain hσ hF ht).1)
    (norm_le_hsNorm hσ (duhamelVelocity_hs hσ hF ht).1)).trans ?_
  exact (duhamel_trace_bound hσ hF ht).trans (mul_le_mul_of_nonneg_left
    (integral_hsNorm_le hF ht) (add_nonneg (gainBound_nonneg (ht.1.trans ht.2)) zero_le_one))

end Strauss.Ten
