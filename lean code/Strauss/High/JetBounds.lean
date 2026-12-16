module

public import Strauss.High.PatchDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Time and coordinate bounds needed for the translated patch. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}

open Strauss.Weak

theorem radial_div_bound {r D : ℝ} (n : ℕ) (hr : 0 < r) (hrD : r ≤ D) :
    r^(2-(n : ℝ)) / D ≤ r^(1-(n : ℝ)) := by
  rw [div_le_iff₀ (hr.trans_le hrD), show (2 : ℝ)-n = 1-n+1 by ring,
    Real.rpow_add hr, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hrD (by positivity)

theorem norm_field_bound (u : SpacetimeTest n) (z : ℝ × Space n) {C D : ℝ}
    (ht : |dt u z| ≤ C) (hx : ∀ j, |dx j u z| ≤ D) (hd : 0 ≤ D) :
    ‖field u z‖ ≤ Real.sqrt ((n : ℝ) + 1) * (C + D) := by
  have hc := (abs_nonneg _).trans ht
  have h₂ : ∑ j : Fin n, (dx j u z)^2 ≤ ∑ _j : Fin n, (C+D)^2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hx j).trans (le_add_of_nonneg_left hc)) _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_sq, mul_pow, Real.sq_sqrt (by positivity), ← sq_abs (dt u z)]
  exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (ht.trans
    (le_add_of_nonneg_right hd)) 2) h₂).trans_eq (by ring)

theorem patch_time_bound (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hκ' : κ < 1/4)
    (hR : 0 < R) (hRL : R ≤ L) (hl : 0 < l) (hs : l ≤ κ*R)
    (hB : 0 < B) (hk : 5*B*κ^2 ≤ 1) (hb : 0 < b)
    (i : Index n) (t : ℝ) (x : Space n) (hx : ‖x - cubeCenter R i.2‖ ≤ 2*κ*R)
    {C : ℝ} (hC : 0 < C)
    (ht : |deriv (timeCut (i.1*L) L) t| + L*|deriv (deriv (timeCut (i.1*L) L)) t| ≤ C/L) :
    let u := patchTest hκ hκ' hR (hR.trans_le hRL) (alpha p hp) B b l i
    let r := regRadius l (x - cubeCenter R i.2)
    u (t,x) + L^2 * |dt (dt u) (t,x)| ≤
      2*b*(1+C)*l^(nu n p hp) * r^(2-(n : ℝ)) ∧
    |dt u (t,x)| ≤ 2*b*C*l^(nu n p hp) * r^(1-(n : ℝ)) := by
  intro u r
  let y := x - cubeCenter R i.2
  let v := timeCut (i.1*L) L
  let c := spaceCut hκ R y * b * scaledP (alpha p hp) B R l y
  have hL := hR.trans_le hRL
  have hr : 0 < r := regRadius_pos hl y
  have hrL : r ≤ L := (regRadius_upper hR hl hκ' hs hx).2.trans hRL
  have h₀ : 0 ≤ c :=
    mul_nonneg (mul_nonneg (spaceCut_bounds hκ R y).1 hb.le) (scaledP_pos hl hB _ _ _).le
  have h₁ : c ≤ 2*b*l^(nu n p hp) * r^(2-(n : ℝ)) := by
    have hθ := mul_le_of_le_one_left hb.le (spaceCut_bounds hκ R y).2
    have hP := (scaledP_jet hn hB hk hR hl hs hx (alpha p hp)).1
    exact (mul_le_mul hθ ((le_abs_self _).trans hP) (scaledP_pos hl hB _ _ _).le hb.le).trans_eq
      (by dsimp only [r,nu,y]; ring)
  have h₂ : L^2*|deriv (deriv v) t| ≤ C := by
    have h := (le_div_iff₀ hL).mp ((le_add_of_nonneg_left (abs_nonneg _)).trans ht)
    exact le_trans (by dsimp only [v]; exact le_of_eq (by ring)) h
  have h₃ : |deriv v t| ≤ C/L := (le_add_of_nonneg_right (by positivity)).trans ht
  obtain ⟨hdt,hdtt⟩ := patch_time_derivs hκ hκ' hR hL (alpha p hp) B b l i t x
  change dt u (t,x) = c * deriv v t at hdt
  change dt (dt u) (t,x) = c * deriv (deriv v) t at hdtt
  constructor
  · have hv : u (t,x) = c * v t := by
      change spaceCut hκ R y * (b * v t * scaledP (alpha p hp) B R l y) = _
      dsimp only [c]
      ring
    rw [hdtt,hv,abs_mul,abs_of_nonneg h₀]
    calc
      _ = c * (v t + L^2*|deriv (deriv v) t|) := by ring
      _ ≤ c * (1+C) := mul_le_mul_of_nonneg_left (add_le_add (timeCut_bounds _ _ _).2 h₂) h₀
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+C)).trans_eq (by ring)
  · rw [hdt, abs_mul, abs_of_nonneg h₀]
    calc
      _ ≤ _ := mul_le_mul h₁ h₃ (abs_nonneg _) (h₀.trans h₁)
      _ = 2*b*C*l^(nu n p hp) * (r^(2-(n : ℝ))/L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (radial_div_bound n hr hrL) (by positivity)

end Strauss.High.Grid
end
