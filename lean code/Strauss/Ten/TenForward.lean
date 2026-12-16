module

public import Strauss.Ten.ForwardUnique

/-! The positive-time construction for arbitrary smooth compactly supported real data. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {f g : Space 10 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
  (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {ε : ℝ}

theorem tenForward (he : 0 < ε)
    (he' : ε < tenEpsilon p h₂ h₃ (smoothInitial hf hfc) (smoothInitial hg hgc)) :
    ∃ u U V, ForwardSolution p h₂ h₃ (tenCp p h₂ h₃) ε hf hfc hg hgc u U V := by
  have hs := (ten_s_pos p h₂ h₃).le
  have h₁ := smoothInitial_mem hf hfc (add_nonneg hs zero_le_one)
  have h₀ := smoothInitial_mem hg hgc hs
  have hf' := memHs_real_smul h₁ ε
  have hg' := memHs_real_smul h₀ ε
  have ha := memHs_real_smul (initialLap_mem hf hfc hs) ε
  have hl := smoothInitial_lap hf hfc ε
  have hr := smoothInitial_real hf hfc
  have hr' := smoothInitial_real hg hgc
  obtain ⟨hM,v,hv,hP,hm,hb⟩ := ten_mild p h₂ h₃ h₁ h₀ hr hr' he he'
  obtain ⟨u,hu⟩ := integral_sections p h₂ h₃ hf' hg' ha hl
    (AEReal_smul hr ε) (AEReal_smul hr' ε) hv
  have hi := linear_initial ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc)
    ((ε:ℂ) • initialLap hf hfc) (pathForce p h₂ h₃ v.val)
  refine ⟨u,iterateField p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc)
    ((ε:ℂ) • smoothInitial hg hgc) v.val,
    linearVelocity ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc)
      (pathForce p h₂ h₃ v.val),hu,
    fun _ ht ↦ integral_velocity_real p h₂ h₃ (AEReal_smul hr' ε)
      (AEReal_smul (initialLap_real hf hfc) ε) hv ht,
    fun _ hT ↦ integral_timeTrace p h₂ h₃ hf' hg' ha hl hv hT,hi.1,hi.2,
    fun T _ R _ ↦ integral_cylinder p h₂ h₃ hv hu T R,?_,
    ⟨v.val,hv.1,integral_path_sections p h₂ h₃ hv hu,hm⟩,
    fun _ ht ↦ integral_section_equation p h₂ h₃ hv hu ht,hb,?_,?_⟩
  · intro ψ hψ hc
    refine integral_weak p h₂ h₃ hl (smoothInitial_lap hg hgc ε) ?_ ?_ hv hu hψ hc
    · filter_upwards [smoothInitial_scaled hf hfc ε] with x hx
      rw [hx,Complex.ofReal_re]
    · filter_upwards [smoothInitial_scaled hg hgc ε] with x hx
      rw [hx,Complex.ofReal_re]
  · intro t ht
    exact (energy_le_sup hs hf' hg' ha hl (integral_forcing p h₂ h₃ hv).1 ht).trans
      (ten_energy p h₂ h₃ he.le h₁ h₀ ha hl hv hm)
  · intro R hR hsup t ht
    obtain ⟨hsf,hsg⟩ := union_subset_iff.mp hsup
    exact picard_radius p h₂ h₃ hR (smoothInitial_radius hf hfc hsf ε)
      (smoothInitial_radius hg hgc hsg ε) hP ht

end Strauss.Ten
