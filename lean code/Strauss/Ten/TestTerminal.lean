module

public import Strauss.Ten.TestEquation

/-! Truncating time after the support of a test without imposing a zero trace at t = 0. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {φ : ℝ × Space n → ℂ}
variable (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

theorem testCurve_eventually : ∀ᶠ t in atTop, testCurve hφ hc t = 0 := by
  obtain ⟨b,hb⟩ := (testCurve_compact hφ hc).bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht
  exact image_eq_zero_of_notMem_tsupport fun h ↦ ht.not_ge (hb h)

theorem testCurve_terminal :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      testCurve hφ hc t = 0 ∧ testCurve (testDt_smooth hφ) (testDt_compact hc) t = 0 ∧
      testCurve (testBox_smooth hφ) (testBox_compact hc) t = 0 := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((testCurve_eventually hφ hc).and
    ((testCurve_eventually (testDt_smooth hφ) (testDt_compact hc)).and
      (testCurve_eventually (testBox_smooth hφ) (testBox_compact hc))))
  obtain ⟨T,hT⟩ := exists_gt (max 0 b)
  exact ⟨T,(le_max_left _ _).trans_lt hT,fun t ht ↦
    hb t ((le_max_right _ _).trans (hT.le.trans ht))⟩

theorem IntegrableHs.restrict_time {σ : ℝ} {F : ℝ → L2 n} (hF : IntegrableHs σ F forwardTime)
    (T : ℝ) : IntegrableHs σ F (closedTime 0 T) :=
  ⟨ae_mono (closedTime_forward le_rfl) hF.1,hF.2.mono_measure (closedTime_forward le_rfl)⟩

theorem forward_after_zero {T : ℝ} {f : ℝ → ℂ} (hf : Integrable f (closedTime 0 T))
    (hz : ∀ t ≥ T, f t = 0) :
    Integrable f forwardTime ∧ (∫ t, f t ∂forwardTime) = ∫ t, f t ∂closedTime 0 T := by
  have he : ∀ t ∈ Ici 0 \ Icc 0 T, f t = 0 :=
    fun t ht ↦ hz t (le_of_not_ge fun h ↦ ht.2 ⟨ht.1,h⟩)
  exact ⟨IntegrableOn.of_ae_sdiff_eq_zero hf measurableSet_Ici.nullMeasurableSet
    (.of_forall he),setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self he⟩

end Strauss.Ten
