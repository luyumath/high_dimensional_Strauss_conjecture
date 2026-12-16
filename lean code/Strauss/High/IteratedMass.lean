module

public import Strauss.High.CorrectionSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All time slices are controlled by the same weighted mass. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)

theorem IsSupersolution.mass_nonneg (hw : IsSupersolution p r w) (hp : 1 < p) :
    0 ≤ maxMass (total (excess p w)) :=
  maxMass_nonneg
    (mass_bdd (total_cont (excess_continuous hp hw.regular) (hw.outside hp)) hw.tail)
    (fun t ht => integral_nonneg (hw.pos t ht))

theorem IsSupersolution.mass_pos (hw : IsSupersolution p r w) (hp : 1 < p)
    (ht : 0 ≤ t) {x : Space n} (hx : 0 < excess p w (t,x)) :
    0 < maxMass (total (excess p w)) := by
  refine (hw.mass_nonneg hp).lt_of_ne fun he => hx.ne' ?_
  exact (maxMass_zero_iff (excess_continuous hp hw.regular)
    (hw.outside hp) hw.pos hw.tail).mp he.symm t ht x

theorem IsSupersolution.total_le (hw : IsSupersolution p r w) (hp : 1 < p)
    (ht : 0 ≤ t) :
    total (excess p w) t ≤ Real.exp t * maxMass (total (excess p w)) := by
  have h := weighted_le
    (mass_bdd (total_cont (excess_continuous hp hw.regular) (hw.outside hp)) hw.tail) ht
  rwa [weighted, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t)] at h

include s in
theorem CorrectionSequence.initial : IsSupersolution p r w₀ := by
  rw [← s.start]
  exact (s.valid 0).upper

theorem CorrectionSequence.geometric (ht : 0 ≤ t) (j : ℕ) :
    total (excess p (s.value j)) t ≤
      Real.exp t * ((1-cOne p c / 4)^j * maxMass (total (excess p w₀))) :=
  ((s.valid j).upper.total_le hp ht).trans
    (mul_le_mul_of_nonneg_left (s.valid j).bound (Real.exp_pos t).le)

theorem CorrectionSequence.bounded (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : 0 ≤ t) (j : ℕ) :
    total (excess p (s.value j)) t ≤ Real.exp t * maxMass (total (excess p w₀)) := by
  have hpow : (1-cOne p c / 4)^j ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hθ'.le) (sub_le_self _ hθ.le)
  exact (s.geometric ht j).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (s.initial.mass_nonneg hp) hpow) (Real.exp_pos t).le)

end Strauss.High.Grid
end
