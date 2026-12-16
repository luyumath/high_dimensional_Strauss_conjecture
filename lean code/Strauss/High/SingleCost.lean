module

public import Strauss.High.Increment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The cost of the time cutoff in Section 3.4, after integrating out the spatial Laplacian. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {V : Type*} [SeminormedAddCommGroup V] {L R M p μ C γ : ℝ}

theorem split_cost (hp : 1 < p) (hl : 0 < L) (hr : 0 < R)
    {a d : Space n → ℝ} {g : Space n → V}
    (ha : ∀ x, 0 ≤ a x) (hai : Integrable a) (hdi : Integrable d)
    (hi : Integrable (fun x => cost p hp R (a x) (g x)))
    (hu : (∫ x, cost p hp R (a x) (g x) + L^2/R^2 * |d x|) ≤ C * μ) :
    (∫ x, cost p hp R (a x) (g x)) ≤ C * μ ∧ (∫ x, a x) ≤ C * μ * R^2 ∧
      (∫ x, |d x|) ≤ C * μ * (R^2/L^2) := by
  have h₁ (x) : a x / R^2 ≤ cost p hp R (a x) (g x) :=
    le_add_of_nonneg_left (add_nonneg (Real.rpow_nonneg (ha x) _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have h₂ : 0 ≤ ∫ x, cost p hp R (a x) (g x) :=
    integral_nonneg fun x => (div_nonneg (ha x) (sq_nonneg R)).trans (h₁ x)
  have h₃ : 0 ≤ L^2/R^2 * ∫ x, |d x| :=
    mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)
  rw [integral_add hi (hdi.abs.const_mul _), integral_const_mul] at hu
  have hcost := (le_add_of_nonneg_right h₃).trans hu
  have hint := (integral_mono (hai.div_const (R^2)) hi h₁).trans hcost
  rw [integral_div] at hint
  have htime := (le_add_of_nonneg_left h₂).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hr)] at htime
  refine ⟨hcost,(div_le_iff₀ (sq_pos_of_pos hr)).mp hint,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hl),mul_comm]
  exact htime

theorem cutoff_cost (hp : 1 < p) (hm : 0 ≤ M) (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hsmall : R^2/L^2 + M^(p-1)*R^2 ≤ γ)
    {a b d : Space n → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hbox : (∫ x, b x) ≤ ∫ x, |d x|) (ha' : (∫ x, a x) ≤ C*μ*R^2)
    (hd : (∫ x, |d x|) ≤ C*μ*(R^2/L^2)) :
    (∫ x, b x + upperCoeff p * M^(p-1) * a x) ≤ C * upperCoeff p * γ * μ := by
  have hc := (coeffs hp).2.1
  have hc' : 0 ≤ upperCoeff p := zero_le_one.trans hc
  have hl := mul_le_mul_of_nonneg_left ha'
    (mul_nonneg hc' (Real.rpow_nonneg hm (p-1)))
  have ht := (hbox.trans hd).trans
    (le_mul_of_one_le_left (by positivity : 0 ≤ C*μ*(R^2/L^2)) hc)
  have hγ := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ C * upperCoeff p * μ by positivity)
  rw [integral_add hb (ha.const_mul _), integral_const_mul]
  linarith only [ht,hl,hγ]

end Strauss.High.Grid
end
