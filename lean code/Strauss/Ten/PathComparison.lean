module

public import Strauss.Ten.ForwardPath

/-! Direct comparison with an arbitrary local solution of the integral equation, including both traces. -/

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

theorem ForwardSolution.comparePath (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    {w : TenPath p h₂ h₃} (hw : LocalIntegralPath p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w) :
    PathSections p h₂ h₃ w u timeMeasure ∧
    EqOn U (iterateField p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w) Strauss.time ∧
    EqOn V (linearVelocity ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (pathForce p h₂ h₃ w)) Strauss.time := by
  obtain ⟨v,hv,he,huv⟩ := hu.globalPath
  have hl := local_of_global p h₂ h₃ hv
  obtain ⟨heq,hw'⟩ := local_unique p h₂ h₃ hl hw
  refine ⟨?_,huv.trans hw',?_⟩
  · filter_upwards [heq,he] with t ht ht'
    rwa [← ht]
  refine EqOn.trans ?_ (local_velocity_unique p h₂ h₃ hl hw _)
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hT : 0 < (N:ℝ) := lt_of_le_of_lt ht hN
  have hs := (ten_s_pos p h₂ h₃).le
  have h₁ := memHs_real_smul (smoothInitial_mem hf hfc (add_nonneg hs zero_le_one)) ε
  have h₀ := memHs_real_smul (smoothInitial_mem hg hgc hs) ε
  have ha := memHs_real_smul (initialLap_mem hf hfc hs) ε
  have h' := integral_timeTrace p h₂ h₃ h₁ h₀ ha (smoothInitial_lap hf hfc ε) hv hT
  have hm : ∀ᵐ r ∂closedTime 0 N, r ∈ Icc 0 (N:ℝ) := ae_restrict_mem measurableSet_Icc
  exact (trace_unique hs hT (hu.trace _ hT) h' (hm.mono fun _ hr ↦ huv hr.1)).2
    (show t ∈ Icc 0 (N:ℝ) from ⟨ht,hN.le⟩)

end Strauss.Ten
