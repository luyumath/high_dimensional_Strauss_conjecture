module

public import Strauss.High.WeightedComparison
public import Strauss.High.SumBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the two root estimates with a single cone lower bound. -/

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
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ} {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem WeightedCorrectionSequence.ConvergesTo.component_at
    {s : WeightedCorrectionSequence p hp W r σ c C w₀}
    (hl : s.ConvergesTo u) (ht : 0 ≤ t) (i : Fin (n+1)) :
    Tendsto (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j)) t)
      atTop (𝓝 (component u i t)) := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  cases i using Fin.cases with
  | zero => exact (hl.first t).tendsto_at ht'
  | succ k => exact (hl.spatial k t).tendsto_at ht'

theorem WeightedCorrectionSequence.ConvergesTo.sum_limits
    {s : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀}
    (hl : s.ConvergesTo u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hM : maxMass (total (weightedExcess p (weight a b) w₀)) ≤ D * ε^p)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖u.inLp t - sliceLp p w₀ t‖ ≤ seriesFactor p p ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T * ε ∧
    ∀ i, ‖component u i t - sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t‖ ≤
      seriesFactor p (q p hp) ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T * ε^(p / q p hp) := by
  have hρ := sub_nonneg.mpr hθ'.le
  have hρ' := sub_lt_self 1 hθ
  have hC' := mul_pos (inv_pos.mpr (minimumWeight_mem (R := r) ha hb (ht.trans htT)).1) hC
  have h := s.small_data_increments ha hb hσ hC hθ' hD hε hM ht htT
  simp only [mul_left_comm (minimumWeight a b r T)⁻¹ ((3 : ℝ)^p) C] at h
  constructor
  · have ht' : t ∈ Icc 0 T := ⟨ht,htT⟩
    apply le_of_tendsto (((hl.position T).tendsto_at ht').sub
      (tendsto_const_nhds (x := sliceLp p w₀ t))).norm
    refine Eventually.of_forall fun N => ?_
    have he := s.value_difference ht p N 0
    rw [s.start] at he
    change ‖sliceLp p (s.value N) t - sliceLp p w₀ t‖ ≤ _
    rw [he]
    exact small_data_sum hC' hD hρ hρ' (zero_lt_one.trans hp) hε
      (fun j => compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p))
      (fun j => (h j).1) N
  · intro i
    apply le_of_tendsto ((hl.component_at ht i).sub
      (tendsto_const_nhds (x := sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t))).norm
    refine Eventually.of_forall fun N => ?_
    have he := s.derivative_difference ht (q p hp) i N 0
    rw [s.start] at he
    exact he.trans (small_data_sum hC' hD hρ hρ' (zero_lt_one.trans (q_bounds hp).1)
      (Real.rpow_nonneg hε (p / q p hp))
      (fun j => compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp)))
      (fun j => (h j).2) N)

end Strauss.High.Grid
end
