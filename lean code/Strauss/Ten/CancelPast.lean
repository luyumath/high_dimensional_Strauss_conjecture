module

public import Strauss.Ten.ShortTime

/-! Cancellation of past forcing and extension by zero outside the current closed interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {a b T t : ℝ} {F G : ℝ → L2 n}

theorem closedTime_source (hF : Integrable F (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable F volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hF.mono_measure (closedTime_mono le_rfl ht.2))

theorem extendSource_integrable (ha : 0 ≤ a) (hF : Integrable F (closedTime a b)) :
    Integrable ((Icc a b).indicator F) forwardTime := by
  rw [integrable_indicator_iff measurableSet_Icc,IntegrableOn,forwardTime,
    Measure.restrict_restrict_of_subset (show Icc a b ⊆ Ici 0 from fun _ hx ↦ ha.trans hx.1)]
  exact hF

theorem extendSource_size (ha : 0 ≤ a) (b : ℝ) (F : ℝ → L2 n) :
    eLpNorm ((Icc a b).indicator F) 1 forwardTime = eLpNorm F 1 (closedTime a b) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,forwardTime,
    Measure.restrict_restrict_of_subset (show Icc a b ⊆ Ici 0 from fun _ hx ↦ ha.trans hx.1)]
  rfl

theorem cancel_past (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (hpast : F =ᵐ[volume.restrict (Ico 0 a)] G) :
    duhamel (F-G) t = duhamel ((Icc a b).indicator (F-G)) t := by
  apply duhamel_congr
  rw [uIoc_of_le (ha.trans ht.1)]
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hpast] with τ hτ
  intro h
  by_cases hτ' : a ≤ τ
  · exact (indicator_of_mem (show τ ∈ Icc a b from ⟨hτ',h.2.trans ht.2⟩) _).symm
  · rw [indicator_of_notMem (show τ ∉ Icc a b from fun hx ↦ hτ' hx.1),
      Pi.sub_apply,hτ ⟨h.1.le,lt_of_not_ge hτ'⟩,sub_self]

theorem cancel_linear (h k : L2 10) {F G : ℝ → L2 10}
    (hF : Integrable F (closedTime 0 T)) (hG : Integrable G (closedTime 0 T))
    (ha : 0 ≤ a) (hb : b ≤ T) (hpast : F =ᵐ[volume.restrict (Ico 0 a)] G) :
    linearField h k F - linearField h k G =ᵐ[closedTime a b]
      duhamel ((Icc a b).indicator (F-G)) := by
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro t ht
  have ht' := Icc_subset_Icc ha hb ht
  exact (linearField_sub h k (closedTime_source hF ht') (closedTime_source hG ht')).trans
    (cancel_past ha ht hpast)

end Strauss.Ten
