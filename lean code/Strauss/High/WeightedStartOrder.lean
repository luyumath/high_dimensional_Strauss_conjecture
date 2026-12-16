module

public import Strauss.High.WeightedStartWave
public import Strauss.High.StartC1
public import Strauss.High.StartOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison to the linear wave on finite time intervals and for zero data. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem weightedStart_comparison (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x) (α B : ℝ) :
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    ∃ A : ℝ → ℝ, (∀ T, 0 ≤ A T) ∧ ∀ ε ≥ 0,
      let w := startWave V k Φ p B ε
      (∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖w (t,x) - ε*V (t,x)‖ ≤ A T*ε^p) ∧
      (∀ T, ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w (t,x) -
          ε*forwardD (coordinateVector i) V (t,x)‖ ≤ A T*ε^p) := by
  intro k Φ
  have hf' := exterior_data hs hf
  have hk : ContDiffOn ℝ 1 k (forwardDomain n) :=
    (weighted_adjustment ha hb hp hf').1.of_le (by norm_num)
  have hΦ : ContDiffOn ℝ 1 Φ (forwardDomain n) := (barrierPhi_smooth α hr hrR).of_le (by simp)
  have hu : ContDiffOn ℝ 1 (k + B • Φ) (forwardDomain n) := hk.add (hΦ.const_smul B)
  refine linear_comparison (R := R) hV hu ?_ p
  intro t ht x hx
  have hx' : t+r < ‖x‖ := (add_lt_add_right hrR t).trans hx
  have h₁ : k (t,x) = 0 := jetAdjust_outside (weightedDatum_outside hp hf') ht (.inr hx')
  have h₂ : Φ (t,x) = 0 := by
    unfold Φ barrierPhi
    rw [coneCut_zero (z := (t,x)) r hx.le, zero_mul]
  simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_zero, add_zero]

theorem weightedStart_order (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hα : 0 < α) (hr : 0 < r) (hrR : r < R)
    (hB : 0 < B) (he : 0 < ε) (hf : ∀ x, r < ‖x‖ → f x = 0) (V : ℝ × Space n → ℝ) :
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    let w := startWave V k Φ p B ε
    (∀ t ≥ 0, ∀ x, ε * V (t,x) ≤ w (t,x)) ∧
    (ε * V (1,0) < w (1,0)) := by
  intro k Φ w
  have hk : ∀ z, 0 ≤ k z := (weighted_adjustment ha hb hp hf).2.1
  have he' := Real.rpow_pos_of_pos he p
  constructor
  · intro t ht x
    have hΦ : 0 ≤ Φ (t,x) := (barrierPhi_bounds hα hr hrR (z := (t,x)) ht).1
    exact le_add_of_nonneg_right (mul_nonneg he'.le
      (add_nonneg (hk (t,x)) (mul_nonneg hB.le hΦ)))
  · obtain ⟨c,hc,h⟩ := barrier_lower_both n hα (hr.trans hrR) hrR
    have hx : ‖(0 : Space n)‖ ≤ 1+r := by rw [norm_zero]; positivity
    have hΦ : 0 < Φ (1,0) := lt_of_lt_of_le (by positivity) ((h 1 zero_le_one 0 hx).2 le_rfl)
    exact lt_add_of_pos_right _ (mul_pos he'
      (add_pos_of_nonneg_of_pos (hk (1,0)) (mul_pos hB hΦ)))

theorem weightedStart_zero_data (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hα : 0 < α) (hr : 0 < r) (hrR : r < R)
    (hB : 0 < B) (he : 0 < ε) (hf : ∀ x, r < ‖x‖ → f x = 0)
    (hz : ∀ t ≥ 0, ∀ x, V (t,x) = 0) :
    let k := jetAdjust (weightedDatum a b p f)
    let Φ := barrierPhi (n := n) α R r
    let w := startWave V k Φ p B ε
    (∀ t ≥ 0, ∀ x, 0 ≤ w (t,x)) ∧ 0 < w (1,0) := by
  obtain ⟨h,h'⟩ := weightedStart_order ha hb hp hα hr hrR hB he hf V
  constructor
  · intro t ht x
    simpa only [hz t ht x, mul_zero] using h t ht x
  · simpa only [hz 1 zero_le_one 0, mul_zero] using h'

end Strauss.High.Grid
end
