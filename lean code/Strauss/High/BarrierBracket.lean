module

public import Strauss.High.BarrierBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign and upper bound of the cutoff term. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

def cutBracket (a m₀ t s r : ℝ) : ℝ :=
  3 + m₀*t/r - (a+3)*(t*(s+r)/(s^2+r^2))

theorem slope_region (hbR : b < R) (h : deriv (smoothCut (-R) (-b)) (t-r) ≠ 0) :
    t+b < r ∧ r < t+R := by
  have hy : ¬(t-r ≤ -R ∨ -b ≤ t-r) := fun hu =>
    h (smoothCut_slope_zero (neg_lt_neg hbR) hu)
  rcases not_or.mp hy with ⟨h₁,h₂⟩
  constructor <;> linarith

theorem cut_ratio (ht : 0 ≤ t) (hr : 0 < r) (hs : r < s) :
    t*(s+r)/(s^2+r^2) ≤ t/r := by
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hr)
  have hi : (s+r)*r ≤ s^2+r^2 := by
    linarith only [mul_nonneg (hr.trans hs).le (sub_nonneg.mpr hs.le)]
  rw [div_le_div_iff₀ hd hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi ht

theorem cutBracket_bounds (ha : 0 < a) (ham : a < m₀) (ht : 0 ≤ t)
    (hr : t < r) (hs : r < s) : cutBracket a m₀ t s r ∈ Icc 0 (3+m₀) := by
  have hr' := ht.trans_lt hr
  have hs' := hr'.trans hs
  have ht' := div_nonneg ht hr'.le
  have htr := (div_le_one hr').mpr hr.le
  unfold cutBracket
  constructor
  · calc
      _ ≤ 3*(1-t/r) + (m₀-a)*(t/r) :=
        add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr htr))
          (mul_nonneg (sub_nonneg.mpr ham.le) ht')
      _ = 3+m₀*t/r - (a+3)*(t/r) := by ring
      _ ≤ _ := sub_le_sub_left
        (mul_le_mul_of_nonneg_left (cut_ratio ht hr' hs) (by linarith)) _
  · exact (sub_le_self _ (by positivity)).trans
      (add_le_add le_rfl (by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right (ha.trans ham).le htr))

theorem slope_cutBracket_bounds (ha : 0 < a) (ham : a < m₀) (hb : 0 < b)
    (hbR : b < R) (ht : 0 ≤ t) {D : ℝ} (hD : 0 ≤ D)
    (hslope : deriv (smoothCut (-R) (-b)) (t-r) ≤ D) :
    deriv (smoothCut (-R) (-b)) (t-r) * cutBracket a m₀ t (1+t+R) r ∈
      Icc 0 (D*(3+m₀)) := by
  have hm := ha.trans ham
  by_cases h : deriv (smoothCut (-R) (-b)) (t-r) = 0
  · rw [h, zero_mul]
    exact ⟨le_rfl, by positivity⟩
  obtain ⟨hr,hrs⟩ := slope_region hbR h
  have hu := cutBracket_bounds ha ham ht (show t < r by linarith) (show r < 1+t+R by linarith)
  exact ⟨mul_nonneg (smoothCut_slope (neg_lt_neg hbR) _) hu.1,
    mul_le_mul hslope hu.2 hu.1 hD⟩

end Strauss.High.Grid
end
