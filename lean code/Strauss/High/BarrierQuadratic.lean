module

public import Strauss.High.BarrierBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Completing the square in the wave operator before the cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

def boxQuadratic (a m₀ u v : ℝ) : ℝ :=
  6 - 6*(a+3)*u + (a+3)*((2*m₀+a+5)*u^2 + (2*m₀-a-5)*v^2)

theorem box_square_eq (h : 0 < 2*m₀+a+5) (u : ℝ) :
    6 - 6*(a+3)*u + (a+3)*(2*m₀+a+5)*u^2 =
    (a+3)*(2*m₀+a+5)*(u-3/(2*m₀+a+5))^2 + 6 - 9*(a+3)/(2*m₀+a+5) := by
  field_simp
  ring

theorem boxQuadratic_lower (ha : 0 < a) (hm : 5 ≤ m₀) (ham : a < m₀) (u v : ℝ) :
    3/2 ≤ boxQuadratic a m₀ u v := by
  have h : 0 < 2*m₀+a+5 := by linarith
  have hrem : 0 ≤ (a+3)*(2*m₀-a-5)*v^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hd : 9*(a+3)/(2*m₀+a+5) ≤ 9/2 := (div_le_iff₀ h).mpr (by linarith)
  have hs : 0 ≤ (a+3)*(2*m₀+a+5)*(u-3/(2*m₀+a+5))^2 :=
    mul_nonneg (mul_nonneg (by linarith) h.le) (sq_nonneg _)
  calc
    _ ≤ 6 - 6*(a+3)*u + (a+3)*(2*m₀+a+5)*u^2 := by
      rw [box_square_eq h]
      linarith only [hs, hd]
    _ ≤ _ := by
      unfold boxQuadratic
      linarith only [hrem]

theorem time_radius_ratio (ht : 0 ≤ t) (hs : t ≤ s) (hd : 0 < s^2+r^2) :
    (t*s/(s^2+r^2))^2 + (t*r/(s^2+r^2))^2 ≤ 1 := by
  calc
    _ = t^2 / (s^2+r^2) := by field_simp
    _ ≤ 1 := (div_le_one hd).mpr
      ((pow_le_pow_left₀ ht hs 2).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem boxQuadratic_upper (ha : 0 < a) (hm : 5 ≤ m₀) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u^2+v^2 ≤ 1) :
    boxQuadratic a m₀ u v ≤ 6+(a+3)*(2*m₀+a+5) := by
  have h : 0 ≤ a+3 := by linarith
  have h₁ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) h) hu
  have h₂ := mul_le_mul_of_nonneg_right
    (show 2*m₀-a-5 ≤ 2*m₀+a+5 by linarith) (sq_nonneg v)
  have h₃ := mul_le_of_le_one_right (show 0 ≤ 2*m₀+a+5 by linarith) huv
  have h₄ : (2*m₀+a+5)*u^2+(2*m₀-a-5)*v^2 ≤ 2*m₀+a+5 := by
    linarith only [h₂, h₃]
  unfold boxQuadratic
  exact add_le_add (sub_le_self _ h₁) (mul_le_mul_of_nonneg_left h₄ h)

theorem boxQuadratic_bounds (ha : 0 < a) (hm : 5 ≤ m₀) (ham : a < m₀)
    (ht : 0 ≤ t) (hs : t ≤ s) (hd : 0 < s^2+r^2) :
    boxQuadratic a m₀ (t*s/(s^2+r^2)) (t*r/(s^2+r^2)) ∈
      Icc (3/2) (6+(a+3)*(2*m₀+a+5)) :=
  ⟨boxQuadratic_lower ha hm ham _ _,
    boxQuadratic_upper ha hm (div_nonneg (mul_nonneg ht (ht.trans hs)) hd.le)
      (time_radius_ratio ht hs hd)⟩

end Strauss.High.Grid
end
