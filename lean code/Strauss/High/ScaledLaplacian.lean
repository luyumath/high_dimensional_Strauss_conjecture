module

public import Strauss.High.ScaledComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two terms in the rescaled bound (spikelap). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {B κ R l p : ℝ}

theorem scaledU_pow (hp : 1 < p) (hl : 0 < l) (x : Space n) :
    scaledU (alpha p hp) l x ^ p =
      l^(-alpha p hp) * (l⁻¹)^2 * (profileU (l⁻¹ • x) ^ p) := by
  have hu : 0 < profileU (l⁻¹ • x) := radialPower_pos _ _
  rw [scaledU, Real.mul_rpow (Real.rpow_nonneg hl.le _) hu.le, ← Real.rpow_mul hl.le,
    neg_mul, alpha_mul_p hp, show -(alpha p hp + 2) = -alpha p hp - 2 by ring,
    Real.rpow_sub hl, Real.rpow_two, inv_pow, div_eq_mul_inv]

theorem scaledP_neg_lap (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hB : 0 < B) (hR : 0 < R) (hl : 0 < l) (x : Space n) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    ((n : ℝ)-1)/2 * scaledU a l x ^ p + 2*(n-4)*B/R^2 * scaledU a l x ≤
      -PDE.laplacian (scaledP a B R l) x := by
  dsimp only
  let a := alpha p (one_lt_of_pConf_lt hp)
  let y := l⁻¹ • x
  obtain ⟨hh,hs⟩ := profile_laplacian_bounds hn hp y
  have ha : 0 < l^(-a) := Real.rpow_pos_of_pos hl _
  rw [scaledP_laplacian]
  calc
    _ = l^(-a) * (l⁻¹)^2 * (((n : ℝ)-1)/2 * (profileU y)^p +
        B*(l^2/R^2) * (2*(n-4) * profileU y)) := by
          rw [scaledU_pow (one_lt_of_pConf_lt hp) hl, scaledU]
          dsimp only [y, a]
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hh
      (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)

theorem scaled_profile_bounds (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hB : 0 < B) (hκ : 5*B*κ^2 ≤ 1) (hR : 0 < R)
    (hl : 0 < l) (hsmall : l ≤ κ*R) {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    1/2 * scaledU a l x ≤ scaledP a B R l x ∧
    scaledP a B R l x ≤ 2 * scaledU a l x ∧
    ((n : ℝ)-1)/2 * scaledU a l x ^ p + 2*(n-4)*B/R^2 * scaledU a l x ≤
      -PDE.laplacian (scaledP a B R l) x :=
  ⟨scaledP_lower hl hB _ _ _, scaledP_upper hB hκ hR hl hsmall hx _,
    scaledP_neg_lap hn hp hB hR hl x⟩

end Strauss.High.Grid
end
