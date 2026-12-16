module

public import Strauss.High.SlicePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residual and increment bounds at every time on a fixed interval. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}

def IsSupersolution.errorLp (hw : IsSupersolution p r w) (hp : 1 < p) (ht : 0 ≤ t) :
    Lp ℝ 1 (volume : Measure (Space n)) :=
  (memLp_one_iff_integrable.mpr (slice_integrable (excess_continuous hp hw.regular)
    (hw.outside hp) ht)).toLp (fun x => excess p w (t,x))

theorem IsSupersolution.errorLp_norm (hw : IsSupersolution p r w) (hp : 1 < p)
    (ht : 0 ≤ t) :
    ‖hw.errorLp hp ht‖ = total (excess p w) t := by
  have hi := slice_integrable (excess_continuous hp hw.regular) (hw.outside hp) ht
  rw [errorLp, Lp.norm_toLp, toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.1, total]
  exact integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (hw.pos t ht x))

theorem CorrectionSequence.geomres (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖(s.valid j).upper.errorLp hp ht‖ ≤ Real.exp T * maxMass (total (excess p (s.value j))) ∧
    Real.exp T * maxMass (total (excess p (s.value j))) ≤
      Real.exp T * ((1 - cOne p c / 4)^j * maxMass (total (excess p w₀))) := by
  have hw := (s.valid j).upper
  rw [IsSupersolution.errorLp_norm]
  exact ⟨(hw.total_le hp ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) (hw.mass_nonneg hp)),
    mul_le_mul_of_nonneg_left (s.valid j).bound (Real.exp_pos T).le⟩

theorem integrated_cost (u : SpacetimeTest n) (hu : ∀ x, 0 ≤ u (t,x)) (hp : 1 < p) (σ : ℝ) :
    ‖compactLp _ (test_slice u t) (ENNReal.ofReal p)‖ ^ p +
      ‖compactLp _ (field_slice u t) (ENNReal.ofReal (q p hp))‖ ^ q p hp +
      ‖compactLp _ (test_slice u t) 1‖ / σ^2 =
        ∫ x, cost p hp σ (u (t,x)) (field u (t,x)) := by
  have hq := zero_lt_one.trans (q_bounds hp).1
  have hi := (cost_integrable hp (R := σ) (test_slice u t) (field_slice u t)).1
  have hg := field_slice u t
  have hk : Integrable (fun x => ‖field u (t,x)‖ ^ q p hp) :=
    (hg.1.norm.rpow_const fun _ => Or.inr hq.le).integrable_of_hasCompactSupport
      (hg.2.norm.rpow_const hq.ne')
  rw [compactLp_nonneg_power _ hu (zero_lt_one.trans hp), compactLp_power _ hq, compactLp_one _ hu]
  have hsum : Integrable (fun x => u (t,x) ^ p + ‖field u (t,x)‖ ^ q p hp) := hi.add hk
  unfold cost
  rw [integral_add hsum ((test_integrable u t).div_const (σ^2)),
    integral_add hi hk, integral_div]

theorem CorrectionSequence.timeincrement (hσ : 0 < σ) (hC : 0 < C)
    (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ^ p +
      ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ^ q p hp +
      ‖compactLp _ (test_slice (s.patch j) t) 1‖ / σ^2 ≤
        3^p * C * (Real.exp T * ((1 - cOne p c / 4)^j * maxMass (total (excess p w₀)))) := by
  rw [integrated_cost _ (fun x => (s.control j).pos (t,x))]
  have he := (s.geomres ht htT j).1.trans (s.geomres ht htT j).2
  rw [IsSupersolution.errorLp_norm] at he
  exact (s.fixed_scale hσ ht j).trans (mul_le_mul_of_nonneg_left he (by positivity))

end Strauss.High.Grid
end
