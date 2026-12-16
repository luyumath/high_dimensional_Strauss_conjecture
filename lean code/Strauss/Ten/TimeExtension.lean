module

public import Strauss.Ten.ExtendSections

/-! Full real-time extension of the forward representative in Theorem 1.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

/-- On the past half-line the second forward solution runs backwards, with the
velocity negated. The two halves share both the data threshold and the constant. -/
structure TimeExtension (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) (C ε : ℝ)
    {f g : Space 10 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (u : ℝ × Space 10 → ℝ) (U V : ℝ → L2 10)
    (w : ℝ × Space 10 → ℝ) (W Z : ℝ → L2 10) : Prop where
  reverse : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z
  matching : U 0 = W 0 ∧ V 0 = -Z 0
  measurable : Measurable (extendField u w)
  sections : ∀ t, (fun x ↦ (extendField u w (t,x) : ℂ)) =ᵐ[volume] ⇑(extendCurve U W t)
  velocity : ∀ t, AEReal (⇑(extendCurve V (-Z) t))
  traces : HasTimeTrace (s p h₂ h₃) (extendCurve U W) (extendCurve V (-Z)) univ
  regularity : Continuous (fun t ↦ hsValue (s p h₂ h₃ + 1) (extendCurve U W t)) ∧
    ContDiff ℝ 1 (fun t ↦ hsValue (s p h₂ h₃) (extendCurve U W t))
  data : extendCurve U W 0 = (ε:ℂ) • smoothInitial hf hfc ∧
    deriv (extendCurve U W) 0 = (ε:ℂ) • smoothInitial hg hgc ∧
    deriv (fun t ↦ hsValue (s p h₂ h₃) (extendCurve U W t)) 0 =
      hsValue (s p h₂ h₃) ((ε:ℂ) • smoothInitial hg hgc)
  compact : ∀ K, IsCompact K → MemLp (extendField u w) (ENNReal.ofReal p) (volume.restrict K)
  support : ∀ R > 0, tsupport f ∪ tsupport g ⊆ ball 0 R →
    ∀ t, ∀ᵐ x ∂volume, |t|+R < ‖x‖ → extendField u w (t,x) = 0
  tests : ∀ ψ : ℝ × Space 10 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Integrable (weakTerm p (extendField u w) ψ) volume ∧
    (∫ z, weakTerm p (extendField u w) ψ z) = 0 ∧
    (∫ t, ∫ x, extendField u w (t,x) * testBox ψ (t,x) -
      absPower p (extendField u w (t,x)) * ψ (t,x)) = 0

variable {p : ℝ} {h₂ : 2 ≤ p} {h₃ : p ≤ 3} {C ε : ℝ}
variable {f g : Space 10 → ℝ} {hf : ContDiff ℝ ∞ f} {hfc : HasCompactSupport f}
  {hg : ContDiff ℝ ∞ g} {hgc : HasCompactSupport g}
variable {u : ℝ × Space 10 → ℝ} {U V : ℝ → L2 10}
variable {w ψ : ℝ × Space 10 → ℝ} {W Z : ℝ → L2 10}

theorem timeExtension (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hw : ForwardSolution p h₂ h₃ C ε hf hfc hg.neg hgc.neg w W Z) :
    TimeExtension p h₂ h₃ C ε hf hfc hg hgc u U V w W Z := by
  refine ⟨hw,matching_traces hu hw,extendField_meas hu.sections.1 hw.sections.1,
    extend_sections hu hw,extend_real_velocity hu hw,extend_trace hu hw,
    extend_regularity hu hw,extend_initial hu hw,fun _ ↦ extendField_memLp hu hw,
    fun _ ↦ extend_radius hu hw,?_⟩
  intro ψ hψ hc
  obtain ⟨hi,he⟩ := extendField_weak hu hw hψ hc
  exact ⟨hi,he,extendField_weak_iterated hu hw hψ hc⟩

end Strauss.Ten
