module

public import Strauss.Ten.TestWeak

/-! Real spatial integrals of complex L² pairings, including integrability of each term. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

theorem integral_real_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {g : α → ℝ} (hf : Integrable f μ) (he : ∀ᵐ x ∂μ, (f x).re = g x) :
    Integrable g μ ∧ (∫ x, f x ∂μ).re = ∫ x, g x ∂μ := by
  have h : (fun x ↦ RCLike.re (f x)) =ᵐ[μ] g := he
  exact ⟨hf.re.congr h,(integral_re hf).symm.trans (integral_congr_ae h)⟩

variable {n : ℕ} {P Q U V : L2 n} {p q u v : Space n → ℝ}

theorem test_inner_real (hp : ⇑P =ᵐ[volume] fun x ↦ (p x : ℂ))
    (hu : ∀ᵐ x ∂volume, (U x).re = u x) :
    Integrable (fun x ↦ u x * p x) volume ∧
      (inner ℂ P U).re = ∫ x, u x * p x := by
  rw [L2.inner_def]
  refine integral_real_of_ae (L2.integrable_inner (𝕜 := ℂ) P U) ?_
  filter_upwards [hp,hu] with x hx hy
  rw [RCLike.inner_apply,hx,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,hy]

theorem test_inner_diff (hp : ⇑P =ᵐ[volume] fun x ↦ (p x : ℂ))
    (hq : ⇑Q =ᵐ[volume] fun x ↦ (q x : ℂ))
    (hu : ∀ᵐ x ∂volume, (U x).re = u x) (hv : ∀ᵐ x ∂volume, (V x).re = v x) :
    Integrable (fun x ↦ u x * p x - v x * q x) volume ∧
      (inner ℂ P U - inner ℂ Q V).re = ∫ x, u x * p x - v x * q x := by
  obtain ⟨h₁,e₁⟩ := test_inner_real hp hu
  obtain ⟨h₂,e₂⟩ := test_inner_real hq hv
  exact ⟨h₁.sub h₂,by rw [Complex.sub_re,e₁,e₂,integral_sub h₁ h₂]⟩

end Strauss.Ten
