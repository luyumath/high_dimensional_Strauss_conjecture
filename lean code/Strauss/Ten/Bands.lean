module

public import Strauss.Ten.StripDual

/-! Lemma 5.A8. Finite sums with distributional Fourier support in closed annuli. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



theorem band_operator {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤) (h₂ : 2 ≤ r) (h₄ : r ≤ 4)
    (s : Finset ℤ) (f : ℤ → SpatialLp 10 r) :
    ‖bandSum hr s f‖ ≤ bandConstant * bandSize s f := by
  rcases h₂.eq_or_lt with rfl|h₂
  · exact band_two_endpoint s f
  rcases h₄.eq_or_lt with rfl|h₄
  · exact band_four s f
  exact band_interior hr h₂ h₄ s f

theorem bands_uniform {r : ℝ≥0∞} [Fact (1 ≤ r)] (h₂ : 2 ≤ r) (h₄ : r ≤ 4)
    (s : Finset ℤ) (g : ℤ → SpatialLp 10 r)
    (hg : ∀ j ∈ s, InBand j (g j : 𝓢'(Space 10, ℂ))) :
    ‖∑ j ∈ s, g j‖ ≤ bandConstant * √(∑ j ∈ s, ‖g j‖^2) := by
  have hr := (h₄.trans_lt ENNReal.ofNat_lt_top).ne
  have he : bandSum hr s g = ∑ j ∈ s, g j :=
    Finset.sum_congr rfl fun j hj ↦ qLp_reproduce hr (hg j hj)
  rw [← he]
  exact band_operator hr h₂ h₄ s g

/-- Both endpoints are included. The constant precedes the arbitrary finite family. -/
theorem bands {r : ℝ≥0∞} (h₂ : 2 ≤ r) (h₄ : r ≤ 4) :
    letI : Fact (1 ≤ r) := ⟨ENNReal.one_lt_two.le.trans h₂⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℤ) (g : ℤ → SpatialLp 10 r),
      (∀ j ∈ s, InBand j (g j : 𝓢'(Space 10, ℂ))) →
      ‖∑ j ∈ s, g j‖ ≤ C * √(∑ j ∈ s, ‖g j‖^2) := by
  let : Fact (1 ≤ r) := ⟨ENNReal.one_lt_two.le.trans h₂⟩
  exact ⟨bandConstant,bandConstant_pos,bands_uniform h₂ h₄⟩

end Strauss.Ten
