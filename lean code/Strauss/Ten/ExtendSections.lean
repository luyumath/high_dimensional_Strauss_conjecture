module

public import Strauss.Ten.ExtendTrace

/-! All real-time slices of the extended representative and the reflected propagation cone. -/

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

theorem extend_sections (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) (t : ℝ) :
    (fun x ↦ (extendField u w (t,x) : ℂ)) =ᵐ[volume] ⇑(extendCurve U W t) := by
  by_cases ht : 0 ≤ t
  · simpa only [extendField,extendCurve,ite_eq_left ht] using hu.sections.2 t ht
  simpa only [extendField,extendCurve,ite_eq_right ht,reflectTime] using
    hw.sections.2 (-t) (neg_nonneg.mpr (le_of_not_ge ht))

theorem extend_real_velocity (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) (t : ℝ) :
    AEReal (⇑(extendCurve V (-Z) t)) := by
  by_cases ht : 0 ≤ t
  · rw [extendCurve_future ht]
    exact hu.real_velocity t ht
  rw [extendCurve,ite_eq_right ht,Pi.neg_apply]
  exact AEReal_neg (hw.real_velocity _ (neg_nonneg.mpr (le_of_not_ge ht)))

theorem extend_radius (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z)
    {R : ℝ} (hR : 0 < R) (hs : tsupport f ∪ tsupport g ⊆ ball 0 R) (t : ℝ) :
    ∀ᵐ x ∂volume, |t|+R < ‖x‖ → extendField u w (t,x) = 0 := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht,extendField,ite_eq_left ht] using hu.radius hR hs ht
  have hs' : tsupport f ∪ tsupport (-g) ⊆ ball 0 R := by rwa [tsupport_neg]
  simpa only [abs_of_neg (lt_of_not_ge ht),extendField,ite_eq_right ht,reflectTime] using
    hw.radius hR hs' (neg_nonneg.mpr (le_of_not_ge ht))

end Strauss.Ten
