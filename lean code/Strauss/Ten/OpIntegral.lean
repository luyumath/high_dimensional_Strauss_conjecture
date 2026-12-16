module

public import Strauss.Ten.Delayed
public import Strauss.Ten.TraceHs

/-! Integrability on the moving interval, the time integral bound, and recovery from Sobolev coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t τ T K : ℝ} {L : ℝ → L2 n →L[ℂ] L2 n}
    {F : ℝ → L2 n}

theorem time_difference_mem (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 t) :
    t-τ ∈ Icc 0 T := ⟨sub_nonneg.mpr hτ.2,(sub_le_self t hτ.1).trans ht.2⟩

theorem opInterval_integrable (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2))
    (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K) (hF : Integrable F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ L (t-τ) (F τ)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  have hf : IntegrableOn F (Icc 0 t) volume :=
    hF.mono_measure (closedTime_mono le_rfl ht.2)
  have hm : AEStronglyMeasurable (fun τ ↦ (t-τ,F τ)) (closedTime 0 t) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hf.aestronglyMeasurable
  exact (hf.norm.const_mul K).mono' (hc.comp_aestronglyMeasurable hm)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
      (L (t-τ)).le_of_opNorm_le (hb _ (time_difference_mem ht hτ)) _)

theorem opIntegral_bound (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K)
    (hF : Integrable F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    ‖opIntegral L F t‖ ≤ K * ∫ τ in (0:ℝ)..t, ‖F τ‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (.of_forall fun τ hτ ↦ (L (t-τ)).le_of_opNorm_le
      (hb _ (time_difference_mem ht (Ioc_subset_Icc_self hτ))) _) ?_
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((hF.norm.const_mul K).mono_measure (closedTime_mono le_rfl ht.2))

theorem opIntegral_hs {σ γ : ℝ} (hγ : 0 ≤ γ)
    (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2)) (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K)
    {A : ℝ → L2 n →L[ℂ] L2 n}
    (he : ∀ r (k : L2 n), MemHs σ k →
      MemHs γ (A r k) ∧ hsValue γ (A r k) = L r (hsValue σ k))
    (hF : IntegrableHs σ F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    MemHs γ (opIntegral A F t) ∧
      hsValue γ (opIntegral A F t) = opIntegral L (fun τ ↦ hsValue σ (F τ)) t := by
  have h : hsDown hγ (opIntegral L (fun τ ↦ hsValue σ (F τ)) t) = opIntegral A F t := by
    rw [opIntegral,← (hsDown hγ).intervalIntegral_comp_comm
      (opInterval_integrable hc hb hF.2 ht)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hF.1] with τ hτ
    intro hm
    rw [uIoc_of_le ht.1] at hm
    obtain ⟨hs,heq⟩ := he (t-τ) (F τ) (hτ ⟨hm.1.le,hm.2.trans ht.2⟩)
    rw [← heq,hsDown_hsValue hγ hs]
  rw [← h]
  exact ⟨memHs_hsDown hγ _,hsValue_hsDown hγ _⟩

end Strauss.Ten
