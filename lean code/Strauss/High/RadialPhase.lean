module

public import Strauss.High.DecayFromCaps
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Positive radial variable and the one-dimensional Fourier transform in Section 2.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped FourierTransform RealInnerProductSpace
variable {k j : ℕ} {a : ℝ → ℂ} {A u : ℝ}


def radialIntegral (u : ℝ) (a : ℝ → ℂ) : ℂ :=
  ∫ ρ in Ioi (0 : ℝ), Complex.exp (↑(u * ρ) * Complex.I) * a ρ

theorem radialIntegral_fourier (hs : tsupport a ⊆ Icc (1/2) 2) (u : ℝ) :
    radialIntegral u a = 𝓕 a (-u / (2 * Real.pi)) := by
  have h := PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp hs
  unfold radialIntegral
  rw [Real.fourier_eq', setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with ρ
    have hid : -2 * Real.pi * ⟪ρ, -u / (2 * Real.pi)⟫ = u * ρ := by
      rw [Real.inner_apply]
      field_simp
    rw [hid, smul_eq_mul]
  · intro ρ hρ
    have hn : ρ ∉ Icc (1/2 : ℝ) 2 := fun hx => hρ (lt_of_lt_of_le (by norm_num) hx.1)
    rw [h ρ hn, mul_zero]

theorem ray_deriv_L1 (hs : tsupport a ⊆ Icc (1/2) 2)
    (hb : ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a ρ‖ ≤ A) :
    (∫ ρ, ‖iteratedDeriv j a ρ‖) ≤ 3/2 * A := by
  have h := (PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp hs).iteratedDeriv j
  have hz : ∀ ρ ∉ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a ρ‖ = 0 := by
    intro ρ hρ
    rw [h ρ hρ, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  have H := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (f := fun ρ => ‖iteratedDeriv j a ρ‖) (s := Icc (1/2 : ℝ) 2)
    (C := A) measure_Icc_lt_top (fun ρ hρ => by simpa using hb ρ hρ)
  rw [Real.volume_real_Icc, max_eq_left (by norm_num)] at H
  convert H using 1
  ring

theorem ray_integration_by_parts (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Icc (1/2) 2)
    (u : ℝ) (k : ℕ) :
    ‖𝓕 (iteratedDeriv k a) (-u / (2 * Real.pi))‖ = |u| ^ k * ‖radialIntegral u a‖ := by
  have h := PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mp hs
  have hi : ∀ j : ℕ, Integrable (iteratedDeriv j a) :=
    fun j => (h.iteratedDeriv j).integrable_of_continuous
      (PaleyWiener.contDiff_top_iteratedDeriv ha j).continuous
  have hd := Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) ha
    (fun i _ => hi i) (show (k : ℕ∞) ≤ ⊤ from le_top)
  have he : (2 * (Real.pi : ℂ) * Complex.I * ↑(-u / (2 * Real.pi)) : ℂ) =
      -(u : ℂ) * Complex.I := by
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [radialIntegral_fourier hs, hd, norm_smul, norm_pow, he, norm_mul, norm_neg,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem radialIntegral_pow_le (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Icc (1/2) 2)
    (hb : ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv k a ρ‖ ≤ A) (u : ℝ) :
    |u| ^ k * ‖radialIntegral u a‖ ≤ 3/2 * A := by
  rw [← ray_integration_by_parts ha hs]
  exact (Real.norm_fourier_le_integral_norm _ _).trans (ray_deriv_L1 hs hb)

end Strauss.High.Grid
end
