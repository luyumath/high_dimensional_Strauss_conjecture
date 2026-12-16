module

public import Strauss.High.RadialShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factoring the radial derivative before estimating it. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {l r B R d : ℝ}

def shapeSlope (d l B R r : ℝ) : ℝ :=
  (2-d) - l/r * (1-d)/2 + B*(r^2/R^2)*(4-d)

theorem radialShape_hasDerivAt (hr : 0 < r) (d l B R : ℝ) :
    HasDerivAt (radialShape d l B R) (r^(1-d) * shapeSlope d l B R r) r := by
  have hp (k : ℝ) := (hasDerivAt_id' r).rpow_const (p := k) (Or.inl hr.ne')
  have h := ((hp (2-d)).sub ((hp (1-d)).const_mul (l/2))).add
    ((hp (4-d)).const_mul (B/R^2))
  have he : r^((4-d)-1) = r^(1-d) * r^2 := by
    rw [show (4-d)-1 = 1-d+2 by ring, Real.rpow_add hr, Real.rpow_two]
  rw [show 2-d-1 = 1-d by ring, Real.rpow_sub_one hr.ne' (1-d), he] at h
  convert h using 1
  · rfl
  unfold shapeSlope
  ring

theorem shapeSlope_bound (hd : 4 ≤ d) (hl : 0 < l) (hlr : l ≤ r) (hB : 0 < B)
    (hbr : B*(r^2/R^2) ≤ 1) :
    |shapeSlope d l B R r| ≤ 3*d := by
  have hr := hl.trans_le hlr
  have h₁ : |l/r * (1-d)/2| ≤ d := by
    rw [abs_div, abs_mul, abs_of_pos (div_pos hl hr), abs_of_nonpos (show 1-d ≤ 0 by linarith),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha := mul_le_of_le_one_left (show 0 ≤ -(1-d) by linarith) ((div_le_one hr).mpr hlr)
    linarith
  have h₂ : |B*(r^2/R^2)*(4-d)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ B*(r^2/R^2) by positivity),
      abs_of_nonpos (show 4-d ≤ 0 by linarith)]
    exact (mul_le_of_le_one_left (by linarith : 0 ≤ -(4-d)) hbr).trans (by linarith)
  unfold shapeSlope
  refine (abs_add_le _ _).trans ?_
  have h₃ : |2-d| ≤ d := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ := abs_sub (2-d) (l/r * (1-d)/2)
  linarith only [h₁, h₂, h₃, h₄]

end Strauss.High.Grid
end
