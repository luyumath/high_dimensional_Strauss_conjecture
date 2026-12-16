module

public import Strauss.Ten.JointLp
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Strong measurability after taking a continuous scalar function and changing spatial exponent. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
  {g : ℝ × Space n → ℂ} {v : ℝ → SpatialLp n r} {μ : Measure ℝ}

theorem measurable_spatial_dist (hg : StronglyMeasurable g) (w : SpatialLp n q) :
    Measurable (fun t ↦ dist (spatialValue q (fun x ↦ g (t,x))) w) := by
  classical
  have he : (fun t ↦ dist (spatialValue q (fun x ↦ g (t,x))) w) =
      fun t ↦ if eLpNorm (fun x ↦ g (t,x)) q volume < ⊤ then
        (eLpNorm (fun x ↦ g (t,x) - w x) q volume).toReal else dist 0 w := by
    funext t
    by_cases h : eLpNorm (fun x ↦ g (t,x)) q volume < ⊤
    · rw [ite_eq_left h,Lp.dist_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae ((spatialValue_ae (memLp_iff.mpr h)).sub EventuallyEq.rfl))
    · rw [ite_eq_right h,spatialValue,dite_eq_right (mt memLp_iff.mp h)]
  rw [he]
  refine Measurable.ite (measurableSet_lt (measurable_spatial_section hg q) measurable_const)
    ?_ measurable_const
  exact (measurable_spatial_section
    (hg.sub ((Lp.stronglyMeasurable w).comp_measurable measurable_snd)) q).ennreal_toReal

theorem stronglyMeasurable_spatialValue (hq : q ≠ ⊤) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun t ↦ spatialValue q (fun x ↦ g (t,x))) := by
  let _ : MeasurableSpace (SpatialLp n q) := borel _
  let _ : BorelSpace (SpatialLp n q) := ⟨rfl⟩
  have : Fact (q ≠ ⊤) := ⟨hq⟩
  have : SecondCountableTopology (SpatialLp n q) := Lp.SecondCountableTopology
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU ↦ ?_)
  choose r hr hsub using fun y : U ↦ Metric.isOpen_iff.mp hU y.1 y.2
  obtain ⟨A, hA, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : U ↦ Metric.ball y.1 (r y)) (fun _ ↦ Metric.isOpen_ball)
  have hcover : U = ⋃ y : U, Metric.ball y.1 (r y) :=
    Set.Subset.antisymm
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
      (Set.iUnion_subset hsub)
  rw [hcover, ← hcov, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion hA fun y _ ↦
    measurableSet_lt (measurable_spatial_dist hg y.1) (measurable_const (a := r y))

theorem spatialValue_comp_meas (hq : q ≠ ⊤) (hv : AEStronglyMeasurable v μ)
    {φ : ℂ → ℂ} (hφ : Continuous φ) :
    AEStronglyMeasurable (fun t ↦ spatialValue q (φ ∘ ⇑(v t))) μ := by
  obtain ⟨g,hg,he⟩ := joint_spatial hv
  exact (stronglyMeasurable_spatialValue hq (hφ.comp_stronglyMeasurable hg)).aestronglyMeasurable.congr
    (he.mono fun _ ht ↦ spatialValue_congr _ (ht.mono fun _ e ↦ congrArg φ e))

theorem spatialValue_meas (hq : q ≠ ⊤) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t ↦ spatialValue q (v t)) μ :=
  spatialValue_comp_meas hq hv continuous_id

end Strauss.Ten
