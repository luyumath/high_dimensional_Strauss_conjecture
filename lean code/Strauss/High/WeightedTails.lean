module

public import Strauss.High.WeightedRoots
public import Strauss.High.IncrementTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both tails on each compact time interval, for the same global sequence. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ} (s : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀)
variable {J N : ℕ}

theorem WeightedCorrectionSequence.increment_tails
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : 0 ≤ t) (htT : t ≤ T) (hJN : J ≤ N) :
    let A := (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) * maxMass (total (weightedExcess p (weight a b) w₀))
    let ratio := 1 - cOne p c / 4
    let u := fun j => compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)
    let v := fun j => compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))
    ‖(∑ j ∈ Finset.range N, u j) - ∑ j ∈ Finset.range J, u j‖ ≤
      A^p⁻¹ * Real.exp (T / p) * (ratio ^ ((J : ℝ) / p) / (1 - ratio ^ p⁻¹)) ∧
    ‖(∑ j ∈ Finset.range N, v j) - ∑ j ∈ Finset.range J, v j‖ ≤
      A^(q p hp)⁻¹ * Real.exp (T / q p hp) *
        (ratio ^ ((J : ℝ) / q p hp) / (1 - ratio ^ (q p hp)⁻¹)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p hp)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds hp).1.le⟩
  have hmin := (minimumWeight_mem (R := r) ha hb (ht.trans htT)).1
  intro A ratio u v
  have hA : 0 ≤ A := mul_nonneg (by positivity) (s.initial.mass_nonneg hp (isWeight_weight n ha hb))
  have hr : 0 ≤ ratio := sub_nonneg.mpr hθ'.le
  have hr' : ratio < 1 := sub_lt_self _ hθ
  have h := s.root_bounds ha hb hσ hC hθ' le_rfl ht htT
  exact ⟨partial_tail_bound (by positivity) hr hr' (zero_lt_one.trans hp) u
    (fun j => (h j).1) hJN,
    partial_tail_bound (by positivity) hr hr' (zero_lt_one.trans (q_bounds hp).1) v
      (fun j => (h j).2) hJN⟩

end Strauss.High.Grid
end
