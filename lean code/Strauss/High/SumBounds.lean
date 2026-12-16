module

public import Strauss.High.SpacetimeClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two bounds for the series of corrections at J = 0, before comparison with the free wave. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}


def seriesFactor (p d C D ρ T : ℝ) :=
  ((3 : ℝ)^p * C * D)^d⁻¹ * Real.exp (T/d) * (1 / (1 - ρ^d⁻¹))

theorem seriesFactor_nonneg {ρ : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d) :
    0 ≤ seriesFactor p d C D ρ T := by
  have hden := sub_pos.mpr (Real.rpow_lt_one hρ hρ' (inv_pos.mpr hd))
  unfold seriesFactor
  positivity

theorem small_data_sum {X : Type*} [NormedAddCommGroup X] {ρ z : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hd : 0 < d) (hz : 0 ≤ z) (f : ℕ → X)
    (hf : ∀ j : ℕ, ‖f j‖ ≤ ((3 : ℝ)^p * C * D)^d⁻¹ * z * Real.exp (T/d) *
      ρ^((j : ℝ)/d)) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, f j) - ∑ j ∈ Finset.range 0, f j‖ ≤
      seriesFactor p d C D ρ T * z := by
  have hA : 0 ≤ ((3 : ℝ)^p * C * D)^d⁻¹ * z * Real.exp (T/d) := by positivity
  refine (partial_tail_bound hA hρ hρ' hd f hf (Nat.zero_le N)).trans_eq ?_
  rw [Nat.cast_zero,zero_div,Real.rpow_zero,seriesFactor]
  ring

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.sum_limits
    {s : CorrectionSequence p hp r σ c C w₀}
    (hl : s.ConvergesTo u)
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hM : maxMass (total (excess p w₀)) ≤ D * ε^p)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖u.inLp t - sliceLp p w₀ t‖ ≤ seriesFactor p p C D (1 - cOne p c / 4) T * ε ∧
    ∀ i, ‖component u i t - sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t‖ ≤
      seriesFactor p (q p hp) C D (1 - cOne p c / 4) T * ε^(p / q p hp) := by
  have hρ := sub_nonneg.mpr hθ'.le
  have hρ' := sub_lt_self 1 hθ
  have h := s.small_data_increments hσ hC hθ' hD hε hM ht htT
  constructor
  · have ht' : t ∈ Icc 0 T := ⟨ht,htT⟩
    apply le_of_tendsto (((hl.position T).tendsto_at ht').sub
      (tendsto_const_nhds (x := sliceLp p w₀ t))).norm
    refine Eventually.of_forall fun N => ?_
    have he := s.value_difference ht p N 0
    rw [s.start] at he
    change ‖sliceLp p (s.value N) t - sliceLp p w₀ t‖ ≤ _
    rw [he]
    exact small_data_sum hC hD hρ hρ' (zero_lt_one.trans hp) hε
      (fun j => compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p))
      (fun j => (h j).1) N
  · intro i
    apply le_of_tendsto ((hl.component_at ht i).sub
      (tendsto_const_nhds (x := sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t))).norm
    refine Eventually.of_forall fun N => ?_
    have he := s.derivative_difference ht (q p hp) i N 0
    rw [s.start] at he
    exact he.trans (small_data_sum hC hD hρ hρ' (zero_lt_one.trans (q_bounds hp).1)
      (Real.rpow_nonneg hε (p / q p hp))
      (fun j => compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp)))
      (fun j => (h j).2) N)

end Strauss.High.Grid
end
