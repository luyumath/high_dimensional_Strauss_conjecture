module

public import Strauss.High.BarrierWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the wave operator before multiplying by the cone cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrierF_time_bound (ha : 0 < a) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    t * |deriv (fun u => barrierF a R (u,x)) t| ≤ (a+3)*barrierF a R (t,x) := by
  have hd := barrierQ_pos (z := (t,x)) hR ht
  have hf := barrierF_pos (z := (t,x)) a hR ht
  have hs : t ≤ 1+t+R := by linarith
  have hs' := ht.trans hs
  have h : t*(1+t+R) / barrierQ R (t,x) ≤ 1 := by
    apply (div_le_one hd).mpr
    change t*(1+t+R) ≤ (1+t+R)^2 + ‖x‖^2
    nlinarith only [mul_le_mul_of_nonneg_right hs hs', sq_nonneg ‖x‖]
  rw [barrierF_time_D a hR ht, neg_mul, neg_div, neg_mul, abs_neg, abs_of_pos (by positivity)]
  calc
    _ = (a+3)*barrierF a R (t,x) * (t*(1+t+R) / barrierQ R (t,x)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

theorem barrierF_wave_scaled (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    t^2 * forwardWave (barrierF a R) (t,x) =
      (a+3)*barrierF a R (t,x) *
        ((2*m n+a+5)*(t*(1+t+R)/barrierQ R (t,x))^2 +
          (2*m n-a-5)*(t*‖x‖/barrierQ R (t,x))^2) := by
  rw [barrierF_wave a hR ht, div_pow, div_pow]
  ring

theorem barrierF_wave_bound (hn : 11 ≤ n) (ha : 0 < a) (ham : a < m n)
    (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    t^2 * |forwardWave (barrierF a R) (t,x)| ≤
      (a+3)*barrierF a R (t,x)*(2*m n+a+5) := by
  have hm := five_le_m hn
  have hs : t ≤ 1+t+R := by linarith
  have hd := barrierQ_pos (z := (t,x)) hR ht
  have hf := barrierF_pos (z := (t,x)) a hR ht
  have ha' : 0 < 2*m n+a+5 := by linarith
  have hb' : 0 < 2*m n-a-5 := by linarith
  let u := t*(1+t+R)/barrierQ R (t,x)
  let v := t*‖x‖/barrierQ R (t,x)
  have huv : u^2+v^2 ≤ 1 := time_radius_ratio (r := ‖x‖) ht hs hd
  rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul, barrierF_wave_scaled a hR ht,
    abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (2*m n+a+5)*u^2+(2*m n+a+5)*v^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v))
    _ = (2*m n+a+5)*(u^2+v^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right ha'.le huv

theorem barePhi_wave_eq (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    forwardWave (barePhi a R) (t,x) =
      t*barrierF a R (t,x) * boxQuadratic a (m n)
        (t*(1+t+R)/barrierQ R (t,x)) (t*‖x‖/barrierQ R (t,x)) := by
  rw [barePhi_wave_product a hR ht, barrierF_time_D a hR ht, boxQuadratic]
  rw [show t^3 * forwardWave (barrierF a R) (t,x) =
      t * (t^2 * forwardWave (barrierF a R) (t,x)) by ring,
    barrierF_wave_scaled a hR ht]
  ring

theorem barePhi_wave_bounds (hn : 11 ≤ n) (ha : 0 < a) (ham : a < m n)
    (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    forwardWave (barePhi a R) (t,x) ∈
      Icc (t*barrierF a R (t,x)*(3/2)) (t*barrierF a R (t,x)*(6+(a+3)*(2*m n+a+5))) := by
  have hd := barrierQ_pos (z := (t,x)) hR ht
  have hf := mul_nonneg ht (barrierF_pos (z := (t,x)) a hR ht).le
  have h := boxQuadratic_bounds (s := 1+t+R) (r := ‖x‖) ha (five_le_m hn) ham ht
    (by linarith) hd
  rw [barePhi_wave_eq a hR ht]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hf, mul_le_mul_of_nonneg_left h.2 hf⟩

end Strauss.High.Grid
end
