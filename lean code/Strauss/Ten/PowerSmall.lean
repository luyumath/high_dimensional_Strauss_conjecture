module

public import Strauss.Ten.ForwardFTC
public import Strauss.Ten.Vendor.PDE.Analysis.Calculus.SignedPower

/-! Lemma 5.A5(1). Lipschitz control of the five Taylor errors in the actual fourth difference. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p x h B R : ℝ} {f g w : ℝ → ℝ} {m : ℕ}

theorem absPower_lipschitz (hp : 1 ≤ p) {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |absPower p a - absPower p b| ≤ p * M^(p-1) * |a-b| := by
  have h := Real.norm_rpow_sub_le_on_Icc hp (Set.mem_Icc.mpr ⟨abs_nonneg _,ha⟩)
    (Set.mem_Icc.mpr ⟨abs_nonneg _,hb⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hM := (abs_nonneg _).trans ha
  have hp₀ := zero_le_one.trans hp
  exact h.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by positivity))

theorem higherDiff_real (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Rd.higherDiff k h (fun y ↦ (f y : ℂ)) x = (((fwdDiff h)^[k] f x : ℝ) : ℂ) := by
  rw [Rd.higherDiff_def]
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff] at ih ⊢
    rw [ih, ih, Complex.ofReal_sub]

theorem real_fourth_bound (hB : 0 ≤ B) (hf : ∀ l : ℕ, l ≤ 4 → |f (x + l*h)| ≤ B) :
    |(fwdDiff h)^[4] f x| ≤ 16 * B := by
  have hc : ∀ l : ℕ, l ≤ 4 → ‖(f (x + (l:ℝ) • h) : ℂ)‖ₑ ≤ ENNReal.ofReal B := by
    intro l hl
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (hf l hl)
  have H := Rd.enorm_higherDiff_le_of_bound_steps (f := fun y ↦ (f y : ℂ)) hc
  rw [← Rd.higherDiff_def, higherDiff_real, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs] at H
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 16 * B)).mp
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num at H ⊢
  exact H

theorem real_fourth_compare (hB : 0 ≤ B)
    (hf : ∀ l : ℕ, l ≤ 4 → |f (x + l*h) - g (l*h)| ≤ B) :
    |(fwdDiff h)^[4] f x| ≤ |(fwdDiff h)^[4] g 0| + 16 * B := by
  let d := (fun z ↦ f (z+x)) - g
  have hd : ∀ l : ℕ, l ≤ 4 → |d (0 + l*h)| ≤ B := by
    intro l hl
    simpa only [d, Pi.sub_apply, zero_add, add_comm (l*h) x] using hf l hl
  have hsum := congrFun (fwdDiff_iter_add h d g 4) 0
  rw [show d + g = (fun z ↦ f (z+x)) from sub_add_cancel _ _,
    fwdDiff_iter_comp_add, zero_add, Pi.add_apply] at hsum
  rw [hsum, add_comm ((fwdDiff h)^[4] d 0)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (real_fourth_bound hB hd))

def taylorErrorSum (m : ℕ) (w : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∑ l ∈ range 5, |taylorError m w x (l*h)|

theorem taylorErrorSum_nonneg (m : ℕ) (w : ℝ → ℝ) (x h : ℝ) :
    0 ≤ taylorErrorSum m w x h := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem taylorError_le_sum (m : ℕ) (w : ℝ → ℝ) (x h : ℝ) {l : ℕ} (hl : l ≤ 4) :
    |taylorError m w x (l*h)| ≤ taylorErrorSum m w x h :=
  single_le_sum (f := fun l : ℕ ↦ |taylorError m w x (l*h)|) (fun _ _ ↦ abs_nonneg _)
    (mem_range.mpr (show l < 5 by omega))

def errorConst (p : ℝ) : ℝ := 16 * (p * (2:ℝ)^(p-1))

theorem errorConst_pos (hp : 0 < p) : 0 < errorConst p := by
  unfold errorConst
  positivity

theorem power_fourth_compare (hp : 1 < p) (ht : ∀ y, |w y| ≤ 1)
    (hb : ∀ l : ℕ, l ≤ 4 → |taylorAt m w x (l*h)| ≤ 2) :
    |(fwdDiff h)^[4] (absPower p ∘ w) x| ≤
    |(fwdDiff h)^[4] (absPower p ∘ taylorAt m w x) 0| + errorConst p * taylorErrorSum m w x h := by
  have hp₀ := zero_lt_one.trans hp
  have hs := taylorErrorSum_nonneg m w x h
  rw [errorConst, mul_assoc]
  apply real_fourth_compare (by positivity)
  intro l hl
  exact (absPower_lipschitz hp.le ((ht _).trans (by norm_num : (1:ℝ) ≤ 2)) (hb l hl)).trans
    (mul_le_mul_of_nonneg_left (taylorError_le_sum m w x h hl) (by positivity))

theorem power_fourth_small (hp : 1 < p) (hm : m ≤ 3) (ht : ∀ y, |w y| ≤ 1)
    (hA : 0 < |w x|) (hh : 0 < h) (hhR : h ≤ R) (hb : jetBound m |w x| (jetSize w x) R) :
    |(fwdDiff h)^[4] (absPower p ∘ w) x| ≤
      jetFourthConst p * |w x|^p * (h/R)^4 + errorConst p * taylorErrorSum m w x h := by
  refine (power_fourth_compare hp ht ?_).trans
    (add_le_add (power_jet_difference (zero_lt_one.trans hp).le hm hA hh hhR hb) le_rfl)
  intro l hl
  have hz : |(l:ℝ)*h| ≤ 4*R := by
    rw [abs_of_nonneg (by positivity)]
    have : (l:ℝ) ≤ 4 := by exact_mod_cast hl
    gcongr
  exact (taylorAt_range hb hz).2.trans (by linarith [ht x])

theorem power_fourth_flat (hp : 1 < p) (ht : ∀ y, |w y| ≤ 1)
    (hf : ∀ j ∈ Icc 1 m, jetSize w x j = 0) (h : ℝ) :
    |(fwdDiff h)^[4] (absPower p ∘ w) x| ≤ errorConst p * taylorErrorSum m w x h := by
  have hT := power_fourth_compare (m := m) (x := x) (h := h) hp ht
    (fun l _ ↦ by rw [taylorAt_flat hf]; exact (ht x).trans (by norm_num))
  rw [show absPower p ∘ taylorAt m w x = fun _ ↦ absPower p (w x) by
    funext z; rw [Function.comp_apply, taylorAt_flat hf]] at hT
  simpa only [show (4:ℕ) = 3+1 by rfl, Function.iterate_succ_apply, fwdDiff_const,
    Function.iterate_zero_apply, abs_zero, zero_add] using hT

end Strauss.Ten
