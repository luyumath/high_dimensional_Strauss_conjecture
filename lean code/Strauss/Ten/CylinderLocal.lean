module

public import Strauss.Ten.CylinderLp

/-! Passing from bounded cylinders to the common space-time measure of the project. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric

namespace Strauss.Ten
open Strauss.Free

variable {p : ℝ} {u : ℝ × Space 10 → ℝ} {U F : ℝ → L2 10}

theorem cylinder_restrict (T R : ℝ) :
    (spaceTimeMeasure 10).restrict (Iic T ×ˢ closedBall (0 : Space 10) R) =
      cylinderMeasure T R := by
  unfold spaceTimeMeasure timeMeasure time cylinderMeasure closedTime
  rw [← Measure.prod_restrict,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ici]

theorem compact_cylinder {K : Set (ℝ × Space 10)} (hK : IsCompact K) :
    ∃ T > (0:ℝ), ∃ R > (0:ℝ), K ⊆ Iic T ×ˢ closedBall (0 : Space 10) R := by
  obtain ⟨T,hT⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨max 1 T,lt_of_lt_of_le zero_lt_one (le_max_left _ _),max 1 R,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z hz ↦ ?_⟩
  exact ⟨(le_abs_self z.1).trans ((hT z hz).trans (le_max_right _ _)),
    mem_closedBall_zero_iff.mpr ((hR z hz).trans (le_max_right _ _))⟩

theorem cylinder_local (hp : 1 ≤ p) (hu : Measurable u)
    (hc : ∀ T > 0, ∀ R > 0, cylinderMass p u T R < ⊤) :
    LocallyIntegrable u (spaceTimeMeasure 10) ∧
    LocallyIntegrable (fun z ↦ absPower p (u z)) (spaceTimeMeasure 10) := by
  have h (K : Set (ℝ × Space 10)) (hK : IsCompact K) :
      IntegrableOn u K (spaceTimeMeasure 10) ∧
      IntegrableOn (fun z ↦ absPower p (u z)) K (spaceTimeMeasure 10) := by
    obtain ⟨T,hT,R,hR,hsub⟩ := compact_cylinder hK
    have hi := (cylinder_lp hp hu (hc T hT R hR)).2
    rw [← cylinder_restrict] at hi
    exact ⟨IntegrableOn.mono_set hi.1 hsub,IntegrableOn.mono_set hi.2 hsub⟩
  exact ⟨locallyIntegrable_iff.mpr fun K hK ↦ (h K hK).1,
    locallyIntegrable_iff.mpr fun K hK ↦ (h K hK).2⟩

end Strauss.Ten
