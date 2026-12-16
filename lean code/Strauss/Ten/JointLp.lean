module

public import Strauss.Ten.Besov
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Basic
public import Strauss.Ten.SliceMeasure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Joint representatives, spatial sections and their extended norms for §5.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {μ : Measure ℝ}

theorem joint_spatial {v : ℝ → SpatialLp n r} (hv : AEStronglyMeasurable v μ) :
    ∃ g : ℝ × Space n → ℂ, StronglyMeasurable g ∧
      ∀ᵐ t ∂μ, (fun x ↦ g (t,x)) =ᵐ[volume] ⇑(v t) := by
  obtain ⟨g,hg,he⟩ := hv.stronglyMeasurable_mk.exists_stronglyMeasurable_jointLpRepresentative
  refine ⟨g,hg,?_⟩
  filter_upwards [hv.ae_eq_mk] with t ht
  rw [ht]
  exact he t

theorem measurable_spatial_section {g : ℝ × Space n → ℂ} (hg : StronglyMeasurable g)
    (q : ℝ≥0∞) : Measurable (fun t ↦ eLpNorm (fun x ↦ g (t,x)) q volume) := by
  exact measurable_eLpNorm_section (f := fun t x ↦ g (t,x)) hg.measurable q

variable {f g : Space n → ℂ}

/-- Use zero only where this section fails membership in the target exponent. -/
def spatialValue (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Space n → ℂ) : SpatialLp n r := by
  classical
  exact if h : MemLp f r volume then h.toLp f else 0

theorem spatialValue_eq (h : MemLp f r volume) : spatialValue r f = h.toLp f := by
  rw [spatialValue,dite_eq_left h]

theorem spatialValue_ae (h : MemLp f r volume) : ⇑(spatialValue r f) =ᵐ[volume] f := by
  rw [spatialValue_eq h]
  exact h.coeFn_toLp

theorem spatialValue_eNorm (h : MemLp f r volume) :
    ‖spatialValue r f‖ₑ = eLpNorm f r volume := by
  rw [spatialValue_eq h,Lp.eNorm_toLp]

theorem spatialValue_congr (r : ℝ≥0∞) [Fact (1 ≤ r)] (h : f =ᵐ[volume] g) :
    spatialValue r f = spatialValue r g := by
  by_cases hf : MemLp f r volume
  · have hg := (memLp_congr_ae h).mp hf
    rw [spatialValue_eq hf,spatialValue_eq hg]
    exact hf.toLp_congr hg h
  have hg := mt (memLp_congr_ae (p := r) h).mpr hf
  rw [spatialValue,dite_eq_right hf,spatialValue,dite_eq_right hg]

end Strauss.Ten
