module

public import Strauss.Ten.ForwardSolution

/-! Unpacking (1.8), the two right traces, and the integrability of the actual power of the representative. -/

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

theorem ForwardSolution.regularity (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t ↦ hsValue (s p h₂ h₃+1) (U t)) (Icc 0 T) ∧
    ContDiffOn ℝ 1 (fun t ↦ hsValue (s p h₂ h₃) (U t)) (Icc 0 T) :=
  ⟨(hu.trace T hT).continuous_high,(hu.trace T hT).c1 (uniqueDiffOn_Icc hT)⟩

theorem ForwardSolution.data (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) :
    (∀ᵐ x ∂volume, u (0,x) = ε * f x) ∧
    (∀ᵐ x ∂volume, (derivWithin U Strauss.time 0) x = (↑(ε * g x) : ℂ)) ∧
    derivWithin (fun t ↦ hsValue (s p h₂ h₃) (U t)) Strauss.time 0 =
      hsValue (s p h₂ h₃) ((ε:ℂ) • smoothInitial hg hgc) := by
  have hd := trace_right (ten_s_pos p h₂ h₃).le hu.trace
  refine ⟨initial_section hu.sections hf hfc hu.position,?_,?_⟩
  · rw [hd.1,hu.speed]
    exact smoothInitial_scaled hg hgc ε
  · rw [hd.2,hu.speed]

theorem ForwardSolution.radius (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    {R : ℝ} (hR : 0 < R) (hs : tsupport f ∪ tsupport g ⊆ ball 0 R) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, t+R < ‖x‖ → u (t,x) = 0 :=
  hu.sections.radius ht (hu.support R hR hs t ht)

theorem ForwardSolution.forcing (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) :
    IntegrableHs (s p h₂ h₃) (sectionForce p u) timeMeasure ∧
    ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume, sectionForce p u t x = (absPower p (u (t,x)) : ℂ) := by
  obtain ⟨v,hv,he,_⟩ := hu.path
  have hr : realPath v timeMeasure := by
    filter_upwards [he] with t ht
    filter_upwards [ht] with x hx
    rw [hx,Complex.ofReal_im]
  have hi := (ten_force p h₂ h₃ hv hr).1
  have he' := sectionForce_eq p h₂ h₃ he
  refine ⟨⟨?_,hi.2.congr ?_⟩,sectionForce_ae p h₂ h₃ hv he⟩
  · filter_upwards [hi.1,he'] with t ht hs
    rwa [hs]
  · filter_upwards [he'] with t ht
    rw [ht]

end Strauss.Ten
