module

public import Strauss.High.DerivativeDifference
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Cauchy estimates in the three spaces on each closed time interval. -/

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

theorem uniform_cauchy_of_geometric {V : Type*} [NormedAddCommGroup V]
    {ρ : ℝ} (f : ℕ → ℝ → V) (T A : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d)
    (hb : ∀ {J N : ℕ}, J ≤ N → ∀ t ∈ Icc 0 T,
      ‖f N t - f J t‖ ≤ A * (ρ ^ ((J : ℝ) / d) / (1 - ρ ^ d⁻¹))) :
    UniformCauchySeqOn f atTop (Icc 0 T) := by
  have h := (geometric_root_tail_zero hρ hρ' hd).const_mul A
  rw [mul_zero] at h
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  refine ⟨m, fun N hN J hJ t ht => ?_⟩
  rcases le_total J N with hJN | hNJ
  · rw [dist_eq_norm]
    exact (hb hJN t ht).trans_lt (hm J hJ)
  · rw [dist_comm, dist_eq_norm]
    exact (hb hNJ t ht).trans_lt (hm N hN)

theorem CorrectionSequence.cauchy_p [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (T : ℝ) : UniformCauchySeqOn (fun j => sliceLp p (s.value j)) atTop (Icc 0 T) := by
  let A := (3 : ℝ)^p * C * maxMass (total (excess p w₀))
  apply uniform_cauchy_of_geometric _ _ (A^p⁻¹ * Real.exp (T/p))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans hp)
  intro J N hJN t ht
  rw [s.value_difference ht.1 p N J]
  exact (s.increment_tails hσ hC hθ hθ' ht.1 ht.2 hJN).1

theorem CorrectionSequence.cauchy_q [Fact (1 ≤ ENNReal.ofReal (q p hp))] [NeZero n] (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (T : ℝ) : UniformCauchySeqOn (fun j => sliceLp (q p hp) (s.value j)) atTop (Icc 0 T) := by
  let A := (3 : ℝ)^p * C * maxMass (total (excess p w₀))
  let K := volume.real (ball (0 : Space n) (T+r)) ^ (1 / q p hp - 1/p)
  apply uniform_cauchy_of_geometric _ _ (K * (A^p⁻¹ * Real.exp (T/p)))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans hp)
  intro J N hJN t ht
  refine (s.compare_difference ht.1 ht.2 N J).trans ?_
  rw [mul_assoc K, s.value_difference ht.1 p N J]
  exact mul_le_mul_of_nonneg_left (s.increment_tails hσ hC hθ hθ' ht.1 ht.2 hJN).1
    (Real.rpow_nonneg measureReal_nonneg _)

theorem CorrectionSequence.cauchy_derivative [Fact (1 ≤ ENNReal.ofReal (q p hp))] (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (i : Fin (n+1)) (T : ℝ) : UniformCauchySeqOn
      (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j))) atTop (Icc 0 T) := by
  let A := (3 : ℝ)^p * C * maxMass (total (excess p w₀))
  apply uniform_cauchy_of_geometric _ _ (A^(q p hp)⁻¹ * Real.exp (T / q p hp))
    (sub_nonneg.mpr hθ'.le) (sub_lt_self _ hθ) (zero_lt_one.trans (q_bounds hp).1)
  intro J N hJN t ht
  exact (s.derivative_difference ht.1 _ i N J).trans
    (s.increment_tails hσ hC hθ hθ' ht.1 ht.2 hJN).2

end Strauss.High.Grid
end
