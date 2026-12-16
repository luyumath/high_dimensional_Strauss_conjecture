module

public import Strauss.High.PairLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The geometric error estimate against a test on a finite time slab. -/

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

variable {ψ : SpacetimeTest n}

theorem excess_pair_slice (hp' : 1 < p) (hw : IsSupersolution p r w)
    (hψ : ∀ z, ‖ψ z‖ ≤ A) (ht : 0 ≤ t) :
    ‖∫ x, excess p w (t,x) * ψ (t,x)‖ ≤ A * total (excess p w) t := by
  have hi : Integrable (fun x => excess p w (t,x)) := (slice_cont (excess_continuous hp' hw.regular) ht).integrable_of_hasCompactSupport
    (slice_support (hw.outside hp') ht)
  rw [total,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul A) (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hw.pos t ht x),mul_comm]
  exact mul_le_mul_of_nonneg_right (hψ _) (hw.pos t ht x)

theorem CorrectionSequence.excess_pair_bound
    (hA : 0 ≤ A) (hψ : ∀ z, ‖ψ z‖ ≤ A)
    (hθ' : cOne p c / 4 < 1) (hT : 0 ≤ T) (j : ℕ) :
    ‖∫ t in Icc 0 T, ∫ x, excess p (s.value j) (t,x) * ψ (t,x)‖ ≤
      T * A * Real.exp T * (1-cOne p c / 4)^j * maxMass (total (excess p w₀)) := by
  have hρ := sub_nonneg.mpr hθ'.le
  have hM := s.initial.mass_nonneg hp
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖∫ x, excess p (s.value j) (t,x) * ψ (t,x)‖ ≤
        A * (Real.exp T * ((1-cOne p c / 4)^j * maxMass (total (excess p w₀)))) :=
    (excess_pair_slice hp (s.valid j).upper hψ ht.1).trans (mul_le_mul_of_nonneg_left
      ((s.geometric ht.1 j).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ht.2) (mul_nonneg (pow_nonneg hρ j) hM))) hA)
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top) he).trans_eq ?_
  rw [Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT]
  ring

theorem CorrectionSequence.excess_pair_zero (hθ : 0 < cOne p c / 4)
    (hθ' : cOne p c / 4 < 1) (hT : 0 ≤ T) (ψ : SpacetimeTest n) :
    Tendsto (fun j => ∫ t in Icc 0 T, ∫ x, excess p (s.value j) (t,x) * ψ (t,x)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hθ'.le) (sub_lt_self 1 hθ)
  refine squeeze_zero_norm (s.excess_pair_bound hA' hA hθ' hT) ?_
  simpa only [mul_zero,zero_mul] using
    (hl.const_mul (T * A * Real.exp T)).mul_const (maxMass (total (excess p w₀)))

end Strauss.High.Grid
end
