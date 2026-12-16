module

public import Strauss.High.ScaledGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Space derivatives of h_* on the ball and on the annulus. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R κ B b p : ℝ}

theorem innerCorrection_jet (hn : 11 ≤ n) (hp : 1 < p) (hB : 0 < B) (hb : 0 < b)
    (hk : 5*B*κ^2 ≤ 1) (hR : 0 < R) (hl : 0 < l) (hsmall : l ≤ κ*R)
    {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) (L t₀ t : ℝ) :
    let f := innerCorrection (n := n) (alpha p hp) B b R L l t₀ t
    |f x| ≤ 2*b*l^(nu n p hp) * regRadius l x ^ (2-(n : ℝ)) ∧
    ∀ j : Fin n, |PDE.partialDeriv j f x| ≤
      3*n*b*l^(nu n p hp) * regRadius l x ^ (1-(n : ℝ)) := by
  obtain ⟨h₀,h₁⟩ := scaledP_jet hn hB hk hR hl hsmall hx (alpha p hp)
  obtain ⟨hv,hv'⟩ := timeCut_bounds t₀ L t
  have h : |b * timeCut t₀ L t| ≤ b := by
    rw [abs_of_nonneg (mul_nonneg hb.le hv)]
    exact mul_le_of_le_one_right hb.le hv'
  dsimp only [innerCorrection, nu]
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h h₀ (abs_nonneg _) hb.le).trans_eq (by ring)
  intro j
  have he := PDE.partialDeriv_const_smul (i := j)
    (f := scaledP (alpha p hp) B R l) (x := x) (b * timeCut t₀ L t)
  simp only [smul_eq_mul] at he
  unfold innerCorrection
  rw [he, abs_mul]
  exact (mul_le_mul h (h₁ j) (abs_nonneg _) hb.le).trans_eq (by ring)

theorem annular_power {s : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hl : 0 < l)
    {x : Space n} (hlo : κ*R ≤ ‖x‖) (hs : s ≤ 0) :
    regRadius l x ^ s ≤ κ^s * R^s := by
  rw [← Real.mul_rpow hκ.le hR.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hκ hR) (hlo.trans (regRadius_ge hl x).2) hs

theorem annular_inner (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hB : 0 < B)
    (hb : 0 < b) (hk : 5*B*κ^2 ≤ 1) (hR : 0 < R) (hl : 0 < l)
    (hsmall : l ≤ κ*R) {x : Space n} (hlo : κ*R ≤ ‖x‖) (hx : ‖x‖ ≤ 2*κ*R)
    (L t₀ t : ℝ) :
    let f := innerCorrection (n := n) (alpha p hp) B b R L l t₀ t
    |f x| ≤ (2*b*κ^(2-(n : ℝ))) * l^(nu n p hp) * R^(2-(n : ℝ)) ∧
    ∀ j : Fin n, |PDE.partialDeriv j f x| ≤
      (3*n*b*κ^(1-(n : ℝ))) * l^(nu n p hp) * R^(1-(n : ℝ)) := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  obtain ⟨h₀,h₁⟩ := innerCorrection_jet hn hp hB hb hk hR hl hsmall hx L t₀ t
  constructor
  · exact h₀.trans ((mul_le_mul_of_nonneg_left
      (annular_power hκ hR hl hlo (by linarith : 2-(n : ℝ) ≤ 0))
      (by positivity)).trans_eq (by ring))
  intro j
  exact (h₁ j).trans ((mul_le_mul_of_nonneg_left
    (annular_power hκ hR hl hlo (by linarith : 1-(n : ℝ) ≤ 0))
    (by positivity)).trans_eq (by ring))

end Strauss.High.Grid
end
