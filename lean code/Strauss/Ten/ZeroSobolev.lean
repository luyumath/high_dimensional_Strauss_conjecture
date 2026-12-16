module

public import Strauss.Ten.RealInterpolation
public import Strauss.Ten.ZeroWeight

/-! Lemma 5.A3. Interpolation and the integral near the zero set, including the regularized estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s β : ℝ}

/-- Hölder exponents in the last line of the proof, including zero energy. -/
theorem zeroWeight_exponents (hs : 2 ≤ s) {A B U : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAU : A ≤ U) (hBU : B ≤ U) :
    A ^ ((2 * s - 2) / (2 * s)) * B ^ (1 / s) ≤ U := by
  have hs0 : 0 < s := by linarith
  have ha : 0 ≤ (2 * s - 2) / (2 * s) := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ 1 / s := by positivity
  have hu := hA.trans hAU
  have he : (2 * s - 2) / (2 * s) + 1 / s = 1 := by field_simp; ring
  refine (mul_le_mul (Real.rpow_le_rpow hA hAU ha) (Real.rpow_le_rpow hB hBU hb)
    (Real.rpow_nonneg hB _) (Real.rpow_nonneg hu _)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg hu ha hb, he, Real.rpow_one]

/-- Both constants precede the choice of the compactly supported smooth real function.
The second one is explicitly (2s−1)/(1−β) times the first. -/
theorem zeroWeight_sobolev (hs : 2 ≤ s) (hs' : s < 4) (hβ : 0 < β) (hb : β < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ D = (2 * s - 1) / (1 - β) * C ∧
      ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w), eLpNorm w ⊤ volume ≤ 1 →
      (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ s →
        Integrable (fun x ↦ |iteratedDeriv j w x| ^ (2 * s / j)) ∧
        ∫ x, |iteratedDeriv j w x| ^ (2 * s / j) ≤ C * lineNormSq s hw hc) ∧
      (∀ δ : ℝ, 0 < δ →
        Integrable (fun x ↦ |deriv w x| ^ (2 * s) / (δ + |w x|) ^ β) ∧
        ∫ x, |deriv w x| ^ (2 * s) / (δ + |w x|) ^ β ≤ D * lineNormSq s hw hc) ∧
      IntegrableOn (fun x ↦ |deriv w x| ^ (2 * s) / |w x| ^ β) {x | w x ≠ 0} ∧
      (∫ x in {x | w x ≠ 0}, |deriv w x| ^ (2 * s) / |w x| ^ β) ≤ D * lineNormSq s hw hc := by
  obtain ⟨C, hC, h⟩ := real_interpolation hs hs'
  have hconst : 0 < (2 * s - 1) / (1 - β) := div_pos (by linarith) (by linarith)
  refine ⟨C, _, hC, mul_pos hconst hC, rfl, fun {w} hw hc ht ↦ ?_⟩
  have hw₂ : ContDiff ℝ 2 w := hw.of_le (by simp)
  have hw₁ := abs_le_of_top_le hw hc ht
  have h₁ : ∫ x, |deriv w x| ^ (2 * s) ≤ C * lineNormSq s hw hc := by
    simpa only [iteratedDeriv_one, Nat.cast_one, div_one] using
      h hw hc ht 1 le_rfl (by norm_num; linarith)
  have h₂ : ∫ x, |deriv (deriv w) x| ^ s ≤ C * lineNormSq s hw hc := by
    have hd : iteratedDeriv 2 w = deriv (deriv w) := by
      rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [hd, Nat.cast_ofNat, show 2 * s / 2 = s by ring] using
      h hw hc ht 2 (by decide) (by simpa using hs)
  have hbnd := mul_le_mul_of_nonneg_left (zeroWeight_exponents hs
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) h₁ h₂) hconst.le
  rw [← mul_assoc _ C] at hbnd
  have hreg (δ : ℝ) (hδ : 0 < δ) :=
    (zeroWeight_uniform hδ hβ hb hs hw₂ hc hw₁).trans hbnd
  obtain ⟨hgi, hlim⟩ := zeroWeight_limit hβ hb hs hw₂ hc hw₁
  refine ⟨fun j hj hjs ↦ ⟨?_, h hw hc ht j hj hjs⟩,
    fun δ hδ ↦ ⟨zeroWeight_integrable hδ β hs hw₂ hc, hreg δ hδ⟩, hgi, hlim.trans hbnd⟩
  have hs0 : 0 < s := by linarith
  exact integrable_derivPower hw hc j (by positivity)

end Strauss.Ten
