module

public import Strauss.Ten.TimeExtension

/-! The constructed field solves the unbounded comparison problem as a Besov path. -/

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

theorem ForwardSolution.globalPath (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) :
    ∃ v : TenPath p h₂ h₃,
      IsIntegralPath p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) v timeMeasure ∧
      PathSections p h₂ h₃ v u timeMeasure ∧
      EqOn U (iterateField p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) v) Strauss.time := by
  obtain ⟨v,hv,he,_⟩ := hu.path
  have he' : EqOn U (iterateField p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) v) Strauss.time := by
    intro t ht
    have ha : PathSections p h₂ h₃ v u (closedTime 0 t) :=
      ae_mono (closedTime_forward le_rfl) he
    rw [hu.equation t ht,integral_equation,
      section_duhamel p h₂ h₃ ha (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]
  refine ⟨v,⟨hv,?_,?_⟩,he,he'⟩
  · filter_upwards [he] with t ht
    filter_upwards [ht] with x hx
    rw [hx,Complex.ofReal_im]
  have ha : ∀ᵐ t ∂timeMeasure, t ∈ Ici (0:ℝ) := ae_restrict_mem measurableSet_Ici
  filter_upwards [ha,he] with t ht he''
  rw [← he' ht]
  exact he''.trans (hu.sections.2 t ht)

end Strauss.Ten
