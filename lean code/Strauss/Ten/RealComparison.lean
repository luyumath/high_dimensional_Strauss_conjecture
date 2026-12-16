module

public import Strauss.Ten.PathComparison

/-! Canonical displacements and velocities of arbitrary joint representatives solving the local equation. -/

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

theorem sectionVelocity_eq {F G : ℝ → L2 10} (h : F =ᵐ[timeMeasure] G) :
    EqOn (duhamelVelocity F) (duhamelVelocity G) Strauss.time := by
  intro t ht
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp h] with τ hτ
  intro hm
  rw [uIoc_of_le ht] at hm
  rw [hτ hm.1.le]

theorem ForwardSolution.compareReal (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) {z : ℝ × Space 10 → ℝ}
    (hz : LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) z) :
    u =ᵐ[spaceTimeMeasure 10] z ∧
    EqOn U (linearField ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
    EqOn V (linearVelocity ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
    ∀ W : ℝ → L2 10, RealSections z W → ContinuousOn W Strauss.time → EqOn U W Strauss.time := by
  obtain ⟨he,hw⟩ := hu.unique hz
  obtain ⟨v,hv,hs,huv⟩ := hu.globalPath
  have he' : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume, u (t,x) = z (t,x) :=
    Measure.ae_ae_of_ae_prod he
  have hsz : PathSections p h₂ h₃ v z timeMeasure := by
    filter_upwards [hs,he'] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    rw [hx,hx']
  refine ⟨he,?_,?_,hw⟩
  · intro t ht
    have ha : PathSections p h₂ h₃ v z (closedTime 0 t) :=
      ae_mono (closedTime_forward le_rfl) hsz
    rw [huv ht,integral_equation,linearField_eq,Pi.add_apply,
      section_duhamel p h₂ h₃ ha (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]
  intro t ht
  have hv' := (hu.comparePath (local_of_global p h₂ h₃ hv)).2.2 ht
  rw [hv',linearVelocity,linearVelocity,sectionVelocity_eq (sectionForce_eq p h₂ h₃ hsz) ht]

end Strauss.Ten
