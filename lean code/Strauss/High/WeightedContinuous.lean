module

public import Strauss.High.WeightedDerivativeLp
public import Strauss.High.ContinuousLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Cauchy estimates on finite intervals and continuous limits on the whole forward axis. -/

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
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}

theorem WeightedCorrectionSequence.cauchy_p [Fact (1 ≤ ENNReal.ofReal p)] (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (T : ℝ) : UniformCauchySeqOn (fun j => sliceLp p (s.value j)) atTop (Icc 0 T) := by
  let A := (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) * maxMass (total (weightedExcess p (weight a b) w₀))
  apply uniform_cauchy_of_geometric _ _ (A^p⁻¹ * Real.exp (T/p))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans hp)
  intro J N hJN t ht
  rw [s.value_difference ht.1 p N J]
  exact (s.increment_tails ha hb hσ hC hθ hθ' ht.1 ht.2 hJN).1

theorem WeightedCorrectionSequence.cauchy_q [Fact (1 ≤ ENNReal.ofReal (q p hp))] [NeZero n] (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (T : ℝ) : UniformCauchySeqOn (fun j => sliceLp (q p hp) (s.value j)) atTop (Icc 0 T) := by
  let A := (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) * maxMass (total (weightedExcess p (weight a b) w₀))
  let K := volume.real (ball (0 : Space n) (T+r)) ^ (1 / q p hp - 1/p)
  apply uniform_cauchy_of_geometric _ _ (K * (A^p⁻¹ * Real.exp (T/p)))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans hp)
  intro J N hJN t ht
  refine (s.compare_difference ht.1 ht.2 N J).trans ?_
  rw [mul_assoc K, s.value_difference ht.1 p N J]
  exact mul_le_mul_of_nonneg_left (s.increment_tails ha hb hσ hC hθ hθ' ht.1 ht.2 hJN).1
    (Real.rpow_nonneg measureReal_nonneg _)

theorem WeightedCorrectionSequence.cauchy_derivative [Fact (1 ≤ ENNReal.ofReal (q p hp))] (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (i : Fin (n+1)) (T : ℝ) : UniformCauchySeqOn
      (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j))) atTop (Icc 0 T) := by
  let A := (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) * maxMass (total (weightedExcess p (weight a b) w₀))
  apply uniform_cauchy_of_geometric _ _ (A^(q p hp)⁻¹ * Real.exp (T / q p hp))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans (q_bounds hp).1)
  intro J N hJN t ht
  exact (s.derivative_difference ht.1 _ i N J).trans
    (s.increment_tails ha hb hσ hC hθ hθ' ht.1 ht.2 hJN).2

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem WeightedCorrectionSequence.continuous_limits [NeZero n]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1) :
    ∃ (u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)))
      (v : ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n)))
      (D : Fin (n+1) → ℝ → Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))),
      ContinuousOn u time ∧ ContinuousOn v time ∧ (∀ i, ContinuousOn (D i) time) ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun j => sliceLp p (s.value j)) u atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun j => sliceLp (q p hp) (s.value j)) v atTop (Icc 0 T) ∧
        ∀ i : Fin (n+1), TendstoUniformlyOn
          (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j)))
          (D i) atTop (Icc 0 T) := by
  obtain ⟨u,hu,hup⟩ := continuous_limit_on_time _
    (fun j T => (s.valid j).upper.value_curve (d := p) T) (s.cauchy_p ha hb hσ hC hθ hθ')
  obtain ⟨v,hv,hvq⟩ := continuous_limit_on_time _
    (fun j T => (s.valid j).upper.value_curve (d := q p hp) T) (s.cauchy_q ha hb hσ hC hθ hθ')
  choose D hD hDq using fun i : Fin (n+1) => continuous_limit_on_time _
    (fun j T => (s.valid j).upper.derivative_curve (d := q p hp) (coordinateVector i) T)
    (s.cauchy_derivative ha hb hσ hC hθ hθ' i)
  exact ⟨u,v,D,hu,hv,hD,fun T => ⟨hup T,hvq T,fun i => hDq i T⟩⟩

end Strauss.High.Grid
end
