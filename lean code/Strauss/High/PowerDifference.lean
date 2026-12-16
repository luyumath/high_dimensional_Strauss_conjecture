/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/-
Modified from google-deepmind/formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Analysis/Sobolev/SharpSobolev/Sphere.lean, lines 683–831.
Only the two real-power estimates are retained. Imports, namespace and visibility
were changed. The second estimate stops before dropping the absolute value
inside the integral, so it controls the L¹ difference itself.
See LICENSE.PaperLib in this directory.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Strauss.High.Grid
namespace Reuse

/-- Elementary bound `|(|a|^p - |b|^p)| ≤ p * (|a| + |b|)^(p - 1) * |a - b|` for `p ≥ 1`. -/
theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |(|a| ^ p) - (|b| ^ p)| ≤ p * (|a| + |b|) ^ (p - 1) * |a - b| := by
  wlog hab : |a| ≤ |b| generalizing a b
  · rw [abs_sub_comm, add_comm |a| |b|, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases hab.eq_or_lt with heq | hlt
  · rw [heq, sub_self, abs_zero]; positivity
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc |a| |b|) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ p) (Ioo |a| |b|) := fun t ht ↦
    (Real.hasDerivAt_rpow_const
      (Or.inl ((abs_nonneg a).trans_lt ht.1).ne')).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt hcont hdiff
  have hξpos : 0 < ξ := (abs_nonneg a).trans_lt hξ.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ p) ξ = p * ξ ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hξpos.ne')).deriv
  rw [hderiv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
  have h1 : |(|a| ^ p) - (|b| ^ p)| = p * ξ ^ (p - 1) * (|b| - |a|) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hab
      (by linarith))), ← hmv]
  rw [h1]
  have hξle : ξ ≤ |a| + |b| := hξ.2.le.trans (le_add_of_nonneg_left (abs_nonneg a))
  have hba : |b| - |a| ≤ |a - b| := by
    rw [abs_sub_comm]; exact (le_abs_self _).trans (abs_abs_sub_abs_le b a)
  gcongr

/-- Abstract Hölder difference estimate for weighted `L^p` integrals (`p > 1`). -/
theorem integral_abs_mul_abs_rpow_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p M : ℝ} (hp1 : 1 < p) (hM0 : 0 ≤ M) {g f₁ f₂ : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal p) μ) :
    ∫ x, |g x * |f₁ x| ^ p - g x * |f₂ x| ^ p| ∂μ ≤
      M * p * ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
        (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by
  have hp : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq : 0 < p / (p - 1) := div_pos hp (by linarith)
  have hconj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hp1, by
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hp1']; ring⟩
  have hint_g (f : α → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) :
      Integrable (fun x ↦ g x * |f x| ^ p) μ := by
    have h1 : Integrable (fun x ↦ |f x| ^ p) μ := by
      have hi := hf.integrable_norm_rpow hp0 hptop
      rwa [ENNReal.toReal_ofReal hp.le] at hi
    exact h1.bdd_mul hg (.of_forall hgM)
  let F1 : α → ℝ := fun x ↦ (|f₁ x| + |f₂ x|) ^ (p - 1)
  let F2 : α → ℝ := fun x ↦ |f₁ x - f₂ x|
  have hsum_mem : MemLp (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ :=
    hf₁.abs.add hf₂.abs
  have hF1_mem : MemLp F1 (ENNReal.ofReal (p / (p - 1))) μ := by
    rw [← integrable_norm_rpow_iff
      ((hsum_mem.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
    have h1 : Integrable (fun x ↦ (|f₁ x| + |f₂ x|) ^ p) μ := by
      have hi := hsum_mem.integrable_norm_rpow hp0 hptop
      rw [ENNReal.toReal_ofReal hp.le] at hi
      refine hi.congr (.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only [F1]
    have hnn : 0 ≤ |f₁ x| + |f₂ x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
      mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  have hF2_mem : MemLp F2 (ENNReal.ofReal p) μ := (hf₁.sub hf₂).abs
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
    refine ⟨?_⟩
    have hp1' : p - 1 ≠ 0 := by linarith
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq.le) (inv_nonneg.mpr hp.le),
      show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp.ne', hp1']; ring,
      ENNReal.ofReal_one]
  have hprod_int : Integrable (fun x ↦ F1 x * F2 x) μ := hF1_mem.integrable_mul hF2_mem
  have hpt (x : α) : |g x * |f₁ x| ^ p - g x * |f₂ x| ^ p| ≤ M * p * (F1 x * F2 x) := by
    rw [← mul_sub, abs_mul]
    have hg' : |g x| ≤ M := by simpa only [Real.norm_eq_abs] using hgM x
    calc |g x| * |(|f₁ x| ^ p) - (|f₂ x| ^ p)|
        ≤ M * (p * F1 x * F2 x) :=
          mul_le_mul hg' (abs_rpow_sub_abs_rpow_le hp1.le _ _) (abs_nonneg _) hM0
      _ = M * p * (F1 x * F2 x) := by ring
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
    (.of_forall fun x ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (.of_forall fun x ↦ abs_nonneg _) hF1_mem hF2_mem
  have hF1_norm : (∫ x, F1 x ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) ≤
      ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
        (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) := by
    have hpow_eq : (fun x ↦ F1 x ^ (p / (p - 1))) = fun x ↦ (|f₁ x| + |f₂ x|) ^ p :=
      funext fun x ↦ by
        have hnn : 0 ≤ |f₁ x| + |f₂ x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [← Real.rpow_mul hnn, mul_div_cancel₀ _ (by linarith)]
    rw [hpow_eq]
    have heLp := hsum_mem.eLpNorm_eq_integral_rpow_norm hp0 hptop
    rw [ENNReal.toReal_ofReal hp.le] at heLp
    have htoReal : (eLpNorm (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ).toReal =
        (∫ x, (|f₁ x| + |f₂ x|) ^ p ∂μ) ^ p⁻¹ := by
      rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      congr 2; ext x; rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hexp : 1 / (p / (p - 1)) = p⁻¹ * (p - 1) := by
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hp1']
    rw [hexp, Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) _), ← htoReal]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by linarith)
    have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    have hadd : eLpNorm (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ ≤
        eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ := eLpNorm_add_le hp_ge1
    have hfin1 : eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
      hf₁.abs.eLpNorm_ne_top
    have hfin2 : eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
      hf₂.abs.eLpNorm_ne_top
    have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hadd
    have habs1 : eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ =
        eLpNorm f₁ (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm f₁ hf₁.aestronglyMeasurable
    have habs2 : eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ =
        eLpNorm f₂ (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm f₂ hf₂.aestronglyMeasurable
    rw [ENNReal.toReal_add hfin1 hfin2, habs1, habs2] at hmono
    exact hmono
  have hF2_norm : (∫ x, F2 x ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by
    have heLp := (hf₁.sub hf₂).eLpNorm_eq_integral_rpow_norm hp0 hptop
    rw [ENNReal.toReal_ofReal hp.le] at heLp
    change _ = (eLpNorm (f₁ - f₂) (ENNReal.ofReal p) μ).toReal
    rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _), one_div]
    rfl
  calc (∫ x, |g x * |f₁ x| ^ p - g x * |f₂ x| ^ p| ∂μ) ≤ ∫ x, M * p * (F1 x * F2 x) ∂μ :=
        integral_mono ((hint_g f₁ hf₁).sub (hint_g f₂ hf₂)).abs (hprod_int.const_mul _) hpt
    _ = M * p * ∫ x, F1 x * F2 x ∂μ := integral_const_mul _ _
    _ ≤ M * p * ((∫ x, F1 x ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) *
          (∫ x, F2 x ^ p ∂μ) ^ (1 / p)) := mul_le_mul_of_nonneg_left hhold (by positivity)
    _ ≤ M * p * (((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
          (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal) := by
        rw [hF2_norm]; gcongr
    _ = M * p * ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
          (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by ring

end Reuse

end Strauss.High.Grid
end
