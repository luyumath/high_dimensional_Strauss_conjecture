module

public import Strauss.Ten.LocalSpaces

/-! Theorem 1.2. The ten-dimensional small-data solution, uniqueness and time reversal. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

/-- The constant in (1.9) precedes both initial data. For the real representative
see `ForwardSolution.weak` for (1.3), `ForwardSolution.regularity` and
`ForwardSolution.data` for (1.8) and the two traces, `ForwardSolution.bochner` for
(1.9), and `ForwardSolution.radius` for conditional support. The local classes
use only the equation in (5.17), as made explicit by `localIntegralPath_iff`.
The comparison includes both canonical curves. -/
theorem tenGlobal (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : Space 10 → ℝ)
      (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (u : ℝ × Space 10 → ℝ) (U V : ℝ → L2 10),
      ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V ∧
      (∃ (v : Lp (StrongBesov 10 (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃))
              (tenTime p h₂) timeMeasure)
          (w : Lp (StrongBesov 10 (show 0 < (1:ℝ)/6 by norm_num) (eRho1_ne_top p h₂ h₃))
              (tenTime p h₂) timeMeasure),
          Represents timeMeasure (strongDown (ten_s_pos p h₂ h₃) (eRho0_ne_top p h₂ h₃) 10 ∘ ⇑v) U ∧
          Represents timeMeasure (strongDown (show 0 < (1:ℝ)/6 by norm_num)
            (eRho1_ne_top p h₂ h₃) 10 ∘ ⇑w) U ∧
          ‖v‖ + ‖w‖ ≤ C * ε * (hsNorm (s p h₂ h₃+1) (smoothInitial hf hfc) +
            hsNorm (s p h₂ h₃) (smoothInitial hg hgc))) ∧
      LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) u ∧
      (∀ w : TenPath p h₂ h₃,
        LocalIntegralPath p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w →
        PathSections p h₂ h₃ w u timeMeasure ∧
        EqOn U (iterateField p h₂ h₃
          ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) w) Strauss.time ∧
        EqOn V (linearVelocity
          ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (pathForce p h₂ h₃ w)) Strauss.time) ∧
      (∀ z : ℝ × Space 10 → ℝ,
        LocalDuhamel p h₂ h₃ ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) z →
        u =ᵐ[spaceTimeMeasure 10] z ∧
        EqOn U (linearField
          ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
        EqOn V (linearVelocity
          ((ε:ℂ) • initialLap hf hfc) ((ε:ℂ) • smoothInitial hg hgc) (sectionForce p z)) Strauss.time ∧
        ∀ W : ℝ → L2 10, RealSections z W → ContinuousOn W Strauss.time → EqOn U W Strauss.time) ∧
      (f = 0 → g = 0 → ∀ t ≥ 0, U t = 0 ∧ V t = 0 ∧ ∀ᵐ x ∂volume, u (t,x) = 0) ∧
      ∃ w W Z, TimeExtension p h₂ h₃ C ε hf hfc hg hgc u U V w W Z := by
  refine ⟨tenCp p h₂ h₃,tenCp_pos p h₂ h₃,?_⟩
  intro f g hf hfc hg hgc
  refine ⟨tenEpsilon p h₂ h₃ (smoothInitial hf hfc) (smoothInitial hg hgc),
    tenEpsilon_pos p h₂ h₃ _ _,?_⟩
  intro ε he he'
  obtain ⟨u,U,V,hu⟩ := tenForward p h₂ h₃ hf hfc hg hgc he he'
  obtain ⟨w,W,Z,hw⟩ := tenReverse p h₂ h₃ hf hfc hg hgc he he'
  exact ⟨u,U,V,hu,hu.bochner (tenCp_pos p h₂ h₃).le he.le,hu.mild,
    fun _ ↦ hu.comparePath,fun _ ↦ hu.compareReal,hu.zero,
    w,W,Z,timeExtension hu hw⟩

end Strauss.Ten
