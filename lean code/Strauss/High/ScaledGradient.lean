module

public import Strauss.High.RadiusGradient
public import Strauss.High.ShapeSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero and first order bounds throughout the ball of radius 2κR. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R κ B a : ℝ}

theorem scaledP_fderiv (hl : 0 < l) (a B R : ℝ) (x : Space n) :
    fderiv ℝ (scaledP a B R l) x =
      (l^((n : ℝ)-2-a) * (regRadius l x ^ (1-(n : ℝ)) *
        shapeSlope n l B R (regRadius l x))) • fderiv ℝ (regRadius l) x := by
  have he : scaledP (n := n) a B R l =
      (fun s => l^((n : ℝ)-2-a) * radialShape n l B R s) ∘ regRadius l :=
    funext (scaledP_radius hl a B R)
  rw [he]
  exact (((radialShape_hasDerivAt (regRadius_pos hl x) n l B R).const_mul
    (l^((n : ℝ)-2-a))).comp_hasFDerivAt x (regRadius_diff hl x).hasFDerivAt).fderiv

theorem scaledP_gradient (hn : 11 ≤ n) (hB : 0 < B) (hk : 5*B*κ^2 ≤ 1)
    (hR : 0 < R) (hl : 0 < l) (hsmall : l ≤ κ*R) {x : Space n}
    (hx : ‖x‖ ≤ 2*κ*R) (a : ℝ) :
    ‖fderiv ℝ (scaledP a B R l) x‖ ≤ 3*n * l^((n : ℝ)-2-a) * regRadius l x ^ (1-(n : ℝ)) := by
  have hn' : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr (by omega)
  have hb := scaledS_coeff_le hB hk hR hl hsmall hx
  rw [← regRadius_sq l x] at hb
  have hs := shapeSlope_bound hn' hl (regRadius_ge hl x).1 hB hb
  have hr := regRadius_pos hl x
  rw [scaledP_fderiv hl, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (regRadius_gradient hl x)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity)).trans_eq (by ring)

theorem scaledP_jet (hn : 11 ≤ n) (hB : 0 < B) (hk : 5*B*κ^2 ≤ 1)
    (hR : 0 < R) (hl : 0 < l) (hsmall : l ≤ κ*R) {x : Space n}
    (hx : ‖x‖ ≤ 2*κ*R) (a : ℝ) :
    |scaledP a B R l x| ≤ 2 * l^((n : ℝ)-2-a) * regRadius l x ^ (2-(n : ℝ)) ∧
    ∀ j : Fin n, |PDE.partialDeriv j (scaledP a B R l) x| ≤
      3*n * l^((n : ℝ)-2-a) * regRadius l x ^ (1-(n : ℝ)) := by
  constructor
  · rw [abs_of_pos (scaledP_pos hl hB a R x), mul_assoc, ← scaledU_radius hl]
    exact scaledP_upper hB hk hR hl hsmall hx a
  intro j
  exact (PDE.norm_partialDeriv_le_norm_fderiv j _ _).trans
    (scaledP_gradient hn hB hk hR hl hsmall hx a)

end Strauss.High.Grid
end
