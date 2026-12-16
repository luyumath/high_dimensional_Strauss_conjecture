module

public import Strauss.Ten.ExtendField
public import Strauss.Ten.ReverseData

/-! Local Lᵖ of the full-line representative on arbitrary compact sets. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {p : ℝ} {h₂ : 2 ≤ p} {h₃ : p ≤ 3} {C ε : ℝ}
variable {f g : Space 10 → ℝ} {hf : ContDiff ℝ ∞ f} {hfc : HasCompactSupport f}
  {hg : ContDiff ℝ ∞ g} {hgc : HasCompactSupport g}
variable {u : ℝ × Space 10 → ℝ} {U V : ℝ → L2 10}
variable {w ψ : ℝ × Space 10 → ℝ} {W Z : ℝ → L2 10}

variable {K : Set (ℝ × Space 10)}

theorem ForwardSolution.compact_memLp (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) (hK : IsCompact K) :
    MemLp u (ENNReal.ofReal p) ((spaceTimeMeasure 10).restrict K) := by
  obtain ⟨T,hT,R,hR,hs⟩ := compact_cylinder hK
  have hi := (cylinder_lp (one_le_two.trans h₂) hu.sections.1 (hu.cylinder T hT R hR)).1
  rw [← cylinder_restrict] at hi
  exact hi.mono_measure (Measure.restrict_mono hs le_rfl)

theorem extendField_memLp (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) (hK : IsCompact K) :
    MemLp (extendField u w) (ENNReal.ofReal p) (volume.restrict K) := by
  have hR := hK.image reflectTime_smooth.continuous
  have hp := reflectTime_preserving.restrict_preimage hR.measurableSet
  rw [preimage_image_eq _ reflectTime_involutive.injective] at hp
  have hneg := (hw.compact_memLp hR).comp_measurePreserving hp
  rw [← time_measure_split,Measure.restrict_add]
  refine MemLp.add_measure ((memLp_congr_ae ?_).mpr (hu.compact_memLp hK))
    ((memLp_congr_ae ?_).mpr hneg)
  · filter_upwards [ae_restrict_of_ae future_nonneg] with z hz
    exact extendField_future hz
  · filter_upwards [ae_restrict_of_ae past_neg] with z hz
    exact extendField_past hz

end Strauss.Ten
