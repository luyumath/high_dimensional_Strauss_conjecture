module

public import Strauss.Ten.ExtendLp

/-! Cancellation of the two boundary terms gives the distributional equation on the entire line. -/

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

theorem extendField_weak (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (weakTerm p (extendField u w) ψ) volume ∧
    (∫ z, weakTerm p (extendField u w) ψ z) = 0 := by
  obtain ⟨hp,he⟩ := hu.tests ψ hψ hc
  obtain ⟨hn,he'⟩ := hw.tests (reverseTest ψ) (reverseTest_smooth hψ) (reverseTest_compact hc)
  obtain ⟨hi,hs⟩ := extendField_split hp hn
  refine ⟨hi,?_⟩
  have hb := reverse_boundary f g ψ
  simp only [Pi.neg_apply] at hb
  rw [hs,weakTerm_fubini hp,weakTerm_fubini hn,he,he',hb,
    mul_neg,add_neg_cancel]

theorem extendField_weak_iterated (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ t, ∫ x, extendField u w (t,x) * testBox ψ (t,x) -
      absPower p (extendField u w (t,x)) * ψ (t,x)) = 0 := by
  obtain ⟨hi,he⟩ := extendField_weak hu hw hψ hc
  exact (integral_prod (μ := volume) (ν := volume)
    (weakTerm p (extendField u w) ψ) hi).symm.trans he

end Strauss.Ten
