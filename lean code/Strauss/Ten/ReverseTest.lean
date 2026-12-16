module

public import Strauss.Ten.WeakTerm
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The time reflection changes the sign of the first derivative and commutes with the wave operator. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {ψ φ u w : ℝ × Space 10 → ℝ} {f g : Space 10 → ℝ} {p ε : ℝ}

def reflectTime (z : ℝ × Space 10) : ℝ × Space 10 := (-z.1,z.2)

theorem reflectTime_involutive : Function.Involutive reflectTime := by
  rintro ⟨t,x⟩
  simp [reflectTime]

theorem reflectTime_smooth : ContDiff ℝ ∞ reflectTime :=
  contDiff_fst.neg.prodMk contDiff_snd

def reverseTest (ψ : ℝ × Space 10 → ℝ) := ψ ∘ reflectTime

theorem reverseTest_smooth (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (reverseTest ψ) :=
  hψ.comp reflectTime_smooth

theorem reverseTest_compact (hc : HasCompactSupport ψ) : HasCompactSupport (reverseTest ψ) :=
  hc.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl (Space 10)))

theorem testDt_reverse (ψ : ℝ × Space 10 → ℝ) :
    testDt (reverseTest ψ) = -reverseTest (testDt ψ) := by
  funext z
  exact deriv_comp_neg (fun t ↦ ψ (t,z.2)) z.1

theorem testDt_neg (ψ : ℝ × Space 10 → ℝ) : testDt (-ψ) = -testDt ψ := by
  funext z
  exact deriv.neg (f := fun t ↦ ψ (t,z.2)) (x := z.1)

theorem testBox_reverse (ψ : ℝ × Space 10 → ℝ) :
    testBox (reverseTest ψ) = reverseTest (testBox ψ) := by
  rw [testBox,testDt_reverse,testDt_neg,testDt_reverse,neg_neg]
  rfl

theorem reverse_boundary (f g : Space 10 → ℝ) (ψ : ℝ × Space 10 → ℝ) :
    (∫ x, (-g) x * reverseTest ψ (0,x) - f x * testDt (reverseTest ψ) (0,x)) =
    -(∫ x, g x * ψ (0,x) - f x * testDt ψ (0,x)) := by
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [testDt_reverse]
  simp only [Pi.neg_apply,reverseTest,Function.comp_apply,reflectTime,neg_zero]
  ring

end Strauss.Ten
