module

public import Strauss.High.ScaledIntegral
public import Strauss.High.UniformPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regularized radius in Section 3.3 (4), including both ends of the annulus. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R κ B : ℝ}

def regRadius (l : ℝ) (x : Space n) := Real.sqrt (l^2 + ‖x‖^2)

theorem regRadius_sq (l : ℝ) (x : Space n) :
    regRadius l x ^ 2 = l^2 + ‖x‖^2 :=
  Real.sq_sqrt (by positivity)

theorem regRadius_ge (hl : 0 < l) (x : Space n) :
    l ≤ regRadius l x ∧ ‖x‖ ≤ regRadius l x := by
  unfold regRadius
  exact ⟨(Real.le_sqrt hl.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)),
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem regRadius_pos (hl : 0 < l) (x : Space n) : 0 < regRadius l x :=
  hl.trans_le (regRadius_ge hl x).1

theorem regRadius_upper (hR : 0 < R) (hl : 0 < l) (hκ : κ < 1/4)
    (hsmall : l ≤ κ*R) {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) :
    regRadius l x ≤ Real.sqrt 5 * κ * R ∧ regRadius l x ≤ R := by
  have hk := hl.trans_le hsmall
  have hk' : 0 < κ := pos_of_mul_pos_left hk hR.le
  have hu : regRadius l x ≤ Real.sqrt 5 * κ * R := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    calc
      _ ≤ (κ*R)^2 + (2*κ*R)^2 :=
        add_le_add (pow_le_pow_left₀ hl.le hsmall 2) (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        ring
  have hs : Real.sqrt 5 ≤ 4 := (Real.sqrt_le_iff).mpr (by norm_num)
  exact ⟨hu, hu.trans (mul_le_of_le_one_left hR.le
    ((mul_le_mul_of_nonneg_right hs hk'.le).trans (by linarith)))⟩

theorem regRadius_power (l k : ℝ) (x : Space n) :
    regRadius l x ^ (-k) = (l^2 + ‖x‖^2)^(-k/2) := by
  unfold regRadius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem scaled_radialPower (hl : 0 < l) (a k : ℝ) (x : Space n) :
    l^(-a) * radialPower k (l⁻¹ • x) =
      l^(k-a) * regRadius l x ^ (-k) := by
  rw [regRadius_power, scale_profile k hl, ← mul_assoc, ← Real.rpow_add hl,
    show k-a + -k = -a by ring]
  rfl

end Strauss.High.Grid
end
