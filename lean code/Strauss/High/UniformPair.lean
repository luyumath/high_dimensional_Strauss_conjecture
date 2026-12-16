module

public import Strauss.High.ResidualPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform convergence of the spatial integral in the weak formulation on the whole closed interval. -/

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
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}


theorem uniform_of_difference {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : TendstoUniformlyOn (fun j t => f j t - g t) (fun _ => 0) atTop (Icc 0 T)) :
    TendstoUniformlyOn f g atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with j hj
  intro t ht
  have he := hj t ht
  rw [dist_zero_left] at he
  rw [dist_comm,dist_eq_norm]
  exact he

variable [Fact (1 ≤ ENNReal.ofReal p)]
variable {F : ℕ → ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
variable {y : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

theorem uniform_pair
    (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hF : ∀ j, Weak.RepresentsOn p (Icc 0 T) (F j) (wseq j))
    (hU : Weak.RepresentsOn p (Icc 0 T) y U) (hy : ContinuousOn y (Icc 0 T))
    (hl : TendstoUniformlyOn F y atTop (Icc 0 T))
    (ψ : SpacetimeTest n) :
    TendstoUniformlyOn (fun j t => ∫ x, Weak.residual p W (wseq j) ψ (t,x))
      (fun t => ∫ x, Weak.residual p W U ψ (t,x)) atTop (Icc 0 T) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨A,hA⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨D,hD,hd⟩ := test_dual_bound hp' (Weak.wave ψ) T
  have hp₀ := zero_lt_one.trans hp'
  have hC : 0 ≤ D + A * p * (1+R+R)^(p-1) := by positivity
  apply uniform_of_difference
  refine uniform_error hC hl ?_
  intro j t ht hj
  have hy' : ‖y t‖ ≤ R := (hB t ht).trans (le_max_left _ _)
  have hf : ‖F j t‖ ≤ 1+R := (norm_le_norm_sub_add _ (y t)).trans (add_le_add hj hy')
  have h := residual_pair_le hp' hW ht.1 hA' hA (hF j t ht).symm (hU t ht).symm
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add (hd t ht) ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (add_le_add hf hy')
    (sub_nonneg.mpr hp'.le)) (mul_nonneg hA' hp₀.le)

end Strauss.High.Grid
end
