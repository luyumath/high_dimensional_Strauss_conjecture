module

public import Strauss.High.WeightedDatum
public import Strauss.High.BaseDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial correction in the presence of the space and time weights. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem weightedDatum_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℝ) (f : SpatialTest n)
    (x : Space n) : 0 ≤ weightedDatum a b p f x :=
  mul_nonneg ((isWeight_weight n ha hb).2 (0,x) le_rfl).1.le
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem weightedDatum_outside (hp : 1 < p) (hf : ∀ y, r < ‖y‖ → f y = 0)
    (y : Space n) (hy : r < ‖y‖) : weightedDatum a b p f y = 0 := by
  rw [weightedDatum, datum_power_outside hp hf y hy, mul_zero]

theorem weighted_adjustment (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    (hf : ∀ y, r < ‖y‖ → f y = 0) :
    let G := weightedDatum a b p f
    let k := jetAdjust G
    ContDiffOn ℝ 2 k (forwardDomain n) ∧
    (∀ z, 0 ≤ k z) ∧
    (∀ x, k (0,x) = 0) ∧
    (∀ x, derivWithin (fun t => k (t,x)) time 0 = 0) ∧
    (∀ x v, forwardD v k (0,x) = 0) ∧
    (∀ x v w, forwardD w (forwardD v k) (0,x) = v.1 * w.1 * G x) ∧
    (∀ x, forwardWave k (0,x) = G x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |forwardWave k (t,x) - G x| ≤ C*t) ∧
    tsupport ((forwardDomain n).indicator (forwardWave k)) ⊆
      tsupport ((forwardDomain n).indicator k) ∧
    tsupport ((forwardDomain n).indicator k) ⊆
      {z : ℝ × Space n | z.1 ∈ Icc (0:ℝ) 2 ∧ ‖z.2‖ ≤ z.1 + r} := by
  obtain ⟨_,hL⟩ := weightedDatum_lipschitz ha hb hp f
  exact jet hL (weightedDatum_nonneg ha hb p f) (weightedDatum_outside hp hf)

end Strauss.High.Grid
end
