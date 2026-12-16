module

public import Strauss.Ten.ForwardFacts

/-! Every forward solution belongs to the local comparison class of (5.17). -/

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

theorem ForwardSolution.continuous (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) : ContinuousOn U Strauss.time := by
  intro t ht
  have h : t < t+1 := by linarith
  have hc := (hu.trace _ (lt_of_le_of_lt ht h)).space_continuous (ten_s_pos p h₂ h₃).le
  exact (hc t ⟨ht,h.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds h))

theorem ForwardSolution.mild (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) :
    LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) u := by
  obtain ⟨v,hv,he,_⟩ := hu.path
  refine ⟨hu.sections.1,fun T _ ↦ ⟨v,memTimeBesov_mono hv (closedTime_forward le_rfl),
    ae_mono (closedTime_forward le_rfl) he⟩,?_⟩
  have ht : ∀ᵐ t ∂timeMeasure, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  filter_upwards [ht] with t ht'
  rw [← hu.equation t ht']
  exact hu.sections.2 t ht'

theorem ForwardSolution.unique (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) {z : ℝ × Space 10 → ℝ}
    (hz : LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) z) :
    u =ᵐ[spaceTimeMeasure 10] z ∧
    ∀ W : ℝ → L2 10, RealSections z W → ContinuousOn W Strauss.time → EqOn U W Strauss.time :=
  ⟨localDuhamel_unique p h₂ h₃ hu.mild hz,fun _ he hc ↦
    localDuhamel_same p h₂ h₃ hu.mild hz hu.sections he hu.continuous hc⟩

end Strauss.Ten
