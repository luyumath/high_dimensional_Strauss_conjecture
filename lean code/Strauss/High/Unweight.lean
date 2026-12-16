module

public import Strauss.High.WeightedCost
public import Strauss.High.TimeIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the weight on a fixed time interval after estimating the corrections. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}
variable {V : Type*} [NormedAddCommGroup V] {W : ℝ × Space n → ℝ}


theorem unweight_integral (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    (ht : 0 ≤ t) (htT : t ≤ T) (σ : ℝ) {u : Space n → ℝ} {g : Space n → V}
    (hu : Continuous u ∧ HasCompactSupport u) (hg : Continuous g ∧ HasCompactSupport g)
    (hpos : ∀ x, 0 ≤ u x) (hs : ∀ x, t+R < ‖x‖ → u x = 0 ∧ g x = 0) :
    (∫ x, cost p hp σ (u x) (g x)) ≤
      (minimumWeight a b R T)⁻¹ *
        ∫ x, weightedCost p hp (weight a b (t,x)) σ (u x) (g x) := by
  have hW := isWeight_weight n ha hb
  have hm := (minimumWeight_mem (R := R) ha hb (ht.trans htT)).1
  rw [le_inv_mul_iff₀ hm, ← integral_const_mul]
  refine integral_mono (((cost_integrable hp hu hg).2).const_mul _)
    (weightedCost_integrable hp hW ht hu hg).2 (fun x => ?_)
  rcases le_or_gt ‖x‖ (t+R) with hx | hx
  · exact unweight_point hp (hW.2 (t,x) ht)
      (minimumWeight_le ha hb ht htT hx) (hpos x) (g x) σ
  · obtain ⟨h₀,h₁⟩ := hs x hx
    have hp' := zero_lt_one.trans hp
    have hq := zero_lt_one.trans (q_bounds hp).1
    simp [weightedCost, cost, h₀, h₁, Real.zero_rpow hp'.ne', Real.zero_rpow hq.ne']

theorem unweight_patch (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    (ht : 0 ≤ t) (htT : t ≤ T) (σ : ℝ) (u : SpacetimeTest n)
    (hu : ∀ x, 0 ≤ u (t,x)) (hs : ∀ x, (t,x) ∈ tsupport u → ‖x‖ ≤ t+R) :
    ‖compactLp _ (test_slice u t) (ENNReal.ofReal p)‖ ^ p +
      ‖compactLp _ (field_slice u t) (ENNReal.ofReal (q p hp))‖ ^ q p hp +
      ‖compactLp _ (test_slice u t) 1‖ / σ^2 ≤
      (minimumWeight a b R T)⁻¹ * ∫ x,
        weightedCost p hp (weight a b (t,x)) σ (u (t,x)) (field u (t,x)) := by
  rw [integrated_cost u hu hp σ]
  apply unweight_integral ha hb hp ht htT σ (test_slice u t) (field_slice u t) hu
  intro x hx
  have hv := patch_vanish u (z := (t,x)) (fun h => hx.not_ge (hs x h))
  exact ⟨hv.1,hv.2.2.1⟩

end Strauss.High.Grid
end
