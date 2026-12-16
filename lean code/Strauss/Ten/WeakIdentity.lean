module

public import Strauss.Ten.ZeroField

/-! The individual integrability statements in §1.5 for weight one. -/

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

variable {ψ : ℝ × Space 10 → ℝ}

theorem ForwardSolution.test_integrals (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z ↦ u z * testBox ψ z) (spaceTimeMeasure 10) ∧
    Integrable (fun z ↦ absPower p (u z) * ψ z) (spaceTimeMeasure 10) ∧
    Integrable (fun x ↦ g x * ψ (0,x)) volume ∧
    Integrable (fun x ↦ f x * testDt ψ (0,x)) volume := by
  have hs : Continuous (fun x : Space 10 ↦ ((0:ℝ),x)) := continuous_const.prodMk continuous_id
  obtain ⟨h,h'⟩ := cylinder_local (one_le_two.trans h₂) hu.sections.1 hu.cylinder
  refine ⟨h.integrable_smul_right_of_hasCompactSupport (testBox_smooth hψ).continuous
    (testBox_compact hc),h'.integrable_smul_right_of_hasCompactSupport hψ.continuous hc,?_,?_⟩
  · exact (hg.continuous.mul (hψ.continuous.comp hs)).integrable_of_hasCompactSupport
      (hgc.mul_right (f' := fun x ↦ ψ (0,x)))
  exact (hf.continuous.mul ((testDt_smooth hψ).continuous.comp hs)).integrable_of_hasCompactSupport
    (hfc.mul_right (f' := fun x ↦ testDt ψ (0,x)))

theorem ForwardSolution.weak (hu : ForwardSolution p h₂ h₃ C ε hf hfc hg hgc u U V) :
    Measurable u ∧
    (∀ K, IsCompact K → MemLp u (ENNReal.ofReal p) ((spaceTimeMeasure 10).restrict K)) ∧
    (∀ T > 0, ∀ R > 0, cylinderMass p u T R < ⊤ ∧
      Integrable u (cylinderMeasure T R) ∧
      Integrable (fun z ↦ absPower p (u z)) (cylinderMeasure T R)) ∧
    ∀ φ : ℝ × Space 10 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (weakTerm p u φ) (spaceTimeMeasure 10) ∧
      Integrable (fun x ↦ g x * φ (0,x) - f x * testDt φ (0,x)) volume ∧
      (∫ z, u z * testBox φ z - absPower p (u z) * φ z ∂spaceTimeMeasure 10) =
        ε * ∫ x, g x * φ (0,x) - f x * testDt φ (0,x) := by
  refine ⟨hu.sections.1,fun _ ↦ hu.compact_memLp,?_,?_⟩
  · intro T hT R hR
    have hb := hu.cylinder T hT R hR
    exact ⟨hb,(cylinder_lp (one_le_two.trans h₂) hu.sections.1 hb).2⟩
  intro φ hφ hc
  obtain ⟨hi,he⟩ := hu.tests φ hφ hc
  obtain ⟨_,_,ha,hb⟩ := hu.test_integrals hφ hc
  exact ⟨hi,ha.sub hb,(weakTerm_fubini hi).trans he⟩

end Strauss.Ten
