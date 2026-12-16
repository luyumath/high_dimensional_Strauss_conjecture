module

public import Strauss.Ten.ShortTime

/-! The retarded integrand on the fixed interval [0,T], including the diagonal. -/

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

def delayed (L : ℝ → L2 n →L[ℂ] L2 n) (F : ℝ → L2 n) (t τ : ℝ) :=
  if τ ≤ t then L (t-τ) (F τ) else 0

def opIntegral (L : ℝ → L2 n →L[ℂ] L2 n) (F : ℝ → L2 n) (t : ℝ) :=
  ∫ τ in (0:ℝ)..t, L (t-τ) (F τ)

theorem delayed_eq (L : ℝ → L2 n →L[ℂ] L2 n) (F : ℝ → L2 n) (t : ℝ) :
    delayed L F t = (Iic t).indicator (fun τ ↦ L (t-τ) (F τ)) := by
  funext τ
  simp only [delayed,indicator,mem_Iic]

theorem opIntegral_fixed (L : ℝ → L2 n →L[ℂ] L2 n) (F : ℝ → L2 n) (ht : t ∈ Icc 0 T) :
    opIntegral L F t = ∫ τ, delayed L F t τ ∂closedTime 0 T := by
  have he : Iic t ∩ Icc 0 T = Icc 0 t :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [opIntegral,intervalIntegral.integral_of_le ht.1,delayed_eq,
    integral_indicator measurableSet_Iic,closedTime,Measure.restrict_restrict measurableSet_Iic,
    he,integral_Icc_eq_integral_Ioc]

theorem delayed_bound (hK : 0 ≤ K) (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K)
    (F : ℝ → L2 n) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    ‖delayed L F t τ‖ ≤ K * ‖F τ‖ := by
  unfold delayed
  split
  · exact (L (t-τ)).le_of_opNorm_le (hb _ ⟨sub_nonneg.mpr ‹τ ≤ t›,
      (sub_le_self t hτ.1).trans ht.2⟩) _
  · rw [norm_zero]
    exact mul_nonneg hK (norm_nonneg _)

theorem delayed_meas (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2))
    (hF : Integrable F (closedTime 0 T)) (t : ℝ) :
    AEStronglyMeasurable (delayed L F t) (closedTime 0 T) := by
  rw [delayed_eq]
  have hm : AEStronglyMeasurable (fun τ ↦ (t-τ,F τ)) (closedTime 0 T) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hF.aestronglyMeasurable
  exact (hc.comp_aestronglyMeasurable hm).indicator measurableSet_Iic

theorem delayed_integrable (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2))
    (hK : 0 ≤ K) (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K)
    (hF : Integrable F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    Integrable (delayed L F t) (closedTime 0 T) :=
  (hF.norm.const_mul K).mono' (delayed_meas hc hF t)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hτ ↦ delayed_bound hK hb F ht hτ)

theorem delayed_continuousAt (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2))
    (F : ℝ → L2 n) (hne : τ ≠ t) : ContinuousAt (fun s ↦ delayed L F s τ) t := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hcont : Continuous (fun s ↦ L (s-τ) (F τ)) :=
      hc.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    apply hcont.continuousAt.congr
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact (ite_eq_left (le_of_lt hs)).symm
  · apply (continuousAt_const (y := (0 : L2 n))).congr
    filter_upwards [Iio_mem_nhds h] with s hs
    exact (ite_eq_right (not_le.mpr hs)).symm

theorem continuousOn_opIntegral (hc : Continuous (fun z : ℝ × L2 n ↦ L z.1 z.2))
    (hK : 0 ≤ K) (hb : ∀ r ∈ Icc 0 T, ‖L r‖ ≤ K)
    (hF : Integrable F (closedTime 0 T)) :
    ContinuousOn (opIntegral L F) (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t ↦ ∫ τ, delayed L F t τ ∂closedTime 0 T)
    ?_ (fun _ ht ↦ opIntegral_fixed L F ht)
  intro t _
  refine continuousWithinAt_of_dominated (F := delayed L F)
    (.of_forall (delayed_meas hc hF)) ?_ (hF.norm.const_mul K) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_restrict_of_forall_mem measurableSet_Icc fun _ hτ ↦ delayed_bound hK hb F hs hτ
  · exact (ae_restrict_of_ae (volume.ae_ne t)).mono fun _ h ↦
      (delayed_continuousAt hc F h).continuousWithinAt

end Strauss.Ten
