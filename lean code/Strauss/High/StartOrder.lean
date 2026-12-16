module

public import Strauss.High.StartTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order with respect to the linear solution, including zero initial data. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem startWave_order (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hbR : b < R)
    (hB : 0 < B) (he : 0 < ε) (hf : ∀ x, b < ‖x‖ → f x = 0) (V : ℝ × Space n → ℝ) :
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    let w := startWave V k Φ p B ε
    (∀ t ≥ 0, ∀ x, ε * V (t,x) ≤ w (t,x)) ∧
    (ε * V (1,0) < w (1,0)) := by
  intro k Φ w
  have hk : ∀ z, 0 ≤ k z := (initial_adjustment hp f hf).2.1
  have he' := Real.rpow_pos_of_pos he p
  constructor
  · intro t ht x
    have hΦ : 0 ≤ Φ (t,x) := (barrierPhi_bounds ha hb hbR (z := (t,x)) ht).1
    exact le_add_of_nonneg_right (mul_nonneg he'.le
      (add_nonneg (hk (t,x)) (mul_nonneg hB.le hΦ)))
  · obtain ⟨c,hc,h⟩ := barrier_lower_both n ha (hb.trans hbR) hbR
    have hx : ‖(0 : Space n)‖ ≤ 1+b := by rw [norm_zero]; positivity
    have hΦ : 0 < Φ (1,0) := lt_of_lt_of_le (by positivity) ((h 1 zero_le_one 0 hx).2 le_rfl)
    exact lt_add_of_pos_right _ (mul_pos he'
      (add_pos_of_nonneg_of_pos (hk (1,0)) (mul_pos hB hΦ)))

theorem startWave_zero_data (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hbR : b < R)
    (hB : 0 < B) (he : 0 < ε) (hf : ∀ x, b < ‖x‖ → f x = 0)
    (hz : ∀ t ≥ 0, ∀ x, V (t,x) = 0) :
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    let w := startWave V k Φ p B ε
    (∀ t ≥ 0, ∀ x, 0 ≤ w (t,x)) ∧ 0 < w (1,0) := by
  obtain ⟨h,h'⟩ := startWave_order hp ha hb hbR hB he hf V
  constructor
  · intro t ht x
    simpa only [hz t ht x, mul_zero] using h t ht x
  · simpa only [hz 1 zero_le_one 0, mul_zero] using h'

end Strauss.High.Grid
end
