module

public import Strauss.Ten.SphereOsc
public import Strauss.Ten.Vendor.TauCompat.Analysis.Asymptotics.Fourier.Endpoint

/-! Four integrations by parts for a real amplitude and its complex oscillatory integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def oscIntegral (k a b : ℝ) (u : ℝ → ℝ) : ℂ :=
  ∫ z in a..b, oscillation k z * (u z : ℂ)

def oscBoundary (k a b : ℝ) (g : ℕ → ℝ → ℝ) (j : ℕ) : ℂ :=
  (Complex.I / k) ^ (j+1) *
    (oscillation k a * (g j a : ℂ) - oscillation k b * (g j b : ℂ))

variable {a b k : ℝ} {u : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

theorem intervalIntegrable_complex (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun z ↦ (u z : ℂ)) volume a b := by
  rw [intervalIntegrable_iff] at *
  exact Integrable.ofReal hu

theorem intervalIntegrable_oscillation (k : ℝ) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun z ↦ oscillation k z * (u z : ℂ)) volume a b :=
  (intervalIntegrable_complex hu).continuousOn_mul (continuous_oscillation k).continuousOn

theorem osc_four (hab : a ≤ b) (hk : k ≠ 0)
    (hc : ∀ j < 4, ContinuousOn (g j) (Icc a b))
    (hd : ∀ j < 4, ∀ z ∈ Ioo a b, HasDerivAt (g j) (g (j+1) z) z)
    (hi : IntervalIntegrable (g 4) volume a b) :
    oscIntegral k a b (g 0) = (∑ j ∈ Finset.range 4, oscBoundary k a b g j) +
      (Complex.I / k) ^ 4 * oscIntegral k a b (g 4) := by
  exact Asymptotics.integral_cexp_smul_eq_sum_add_of_hasDerivAt
    (g := fun j z ↦ (g j z : ℂ)) (n := 4) hab hk
    (fun j hj ↦ Complex.continuous_ofReal.comp_continuousOn (hc j hj))
    (fun j hj z hz ↦ (hd j hj z hz).ofReal_comp) (intervalIntegrable_complex hi)

theorem osc_four_vanishing (hab : a ≤ b) (hk : k ≠ 0)
    (hc : ∀ j < 4, ContinuousOn (g j) (Icc a b))
    (hd : ∀ j < 4, ∀ z ∈ Ioo a b, HasDerivAt (g j) (g (j+1) z) z)
    (hi : IntervalIntegrable (g 4) volume a b)
    (hz : ∀ j < 4, g j a = 0 ∧ g j b = 0) :
    oscIntegral k a b (g 0) = (Complex.I / k) ^ 4 * oscIntegral k a b (g 4) := by
  have h : ∀ j ∈ Finset.range 4, oscBoundary k a b g j = 0 := by
    intro j hj
    obtain ⟨hl,hr⟩ := hz j (Finset.mem_range.mp hj)
    simp [oscBoundary,hl,hr]
  rw [osc_four hab hk hc hd hi,Finset.sum_eq_zero h,zero_add]

theorem oscIntegral_le (k : ℝ) (hab : a ≤ b) (u : ℝ → ℝ) :
    ‖oscIntegral k a b u‖ ≤ ∫ z in a..b, |u z| := by
  unfold oscIntegral
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  simp only [norm_mul,norm_oscillation,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem osc_four_le {w : ℝ → ℝ} (hab : a ≤ b)
    (he : oscIntegral k a b u = (Complex.I / k) ^ 4 * oscIntegral k a b w) :
    ‖oscIntegral k a b u‖ ≤ (|k| ^ 4)⁻¹ * ∫ z in a..b, |w z| := by
  rw [he,norm_mul,norm_pow,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    one_div,inv_pow]
  exact mul_le_mul_of_nonneg_left (oscIntegral_le k hab w) (by positivity)

end Strauss.Ten
