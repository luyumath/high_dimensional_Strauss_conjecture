module

public import Strauss.High.WeightedIteration
public import Strauss.High.TimeIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative weighted residuals and their uniform L¹ decay on compact time intervals. -/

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
variable {T : ℝ} (s : WeightedCorrectionSequence p hp W r σ c C w₀)

theorem IsWeightedSupersolution.mass_nonneg (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) (hW : IsWeight W) :
    0 ≤ maxMass (total (weightedExcess p W w)) :=
  maxMass_nonneg
    (mass_bdd (total_cont (weightedExcess_continuous hp hW hw.regular) (hw.outside hp)) hw.tail)
    (fun t ht => integral_nonneg (hw.pos t ht))

theorem IsWeightedSupersolution.mass_pos (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) (hW : IsWeight W)
    (ht : 0 ≤ t) {x : Space n} (hx : 0 < weightedExcess p W w (t,x)) :
    0 < maxMass (total (weightedExcess p W w)) := by
  refine (hw.mass_nonneg hp hW).lt_of_ne fun he => hx.ne' ?_
  exact (maxMass_zero_iff (weightedExcess_continuous hp hW hw.regular)
    (hw.outside hp) hw.pos hw.tail).mp he.symm t ht x

theorem IsWeightedSupersolution.total_le (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) (hW : IsWeight W)
    (ht : 0 ≤ t) :
    total (weightedExcess p W w) t ≤ Real.exp t * maxMass (total (weightedExcess p W w)) := by
  have h := weighted_le
    (mass_bdd (total_cont (weightedExcess_continuous hp hW hw.regular) (hw.outside hp)) hw.tail) ht
  rwa [weighted, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t)] at h

include s in
theorem WeightedCorrectionSequence.initial : IsWeightedSupersolution p r W w₀ := by
  rw [← s.start]
  exact (s.valid 0).upper

theorem WeightedCorrectionSequence.geometric (hW : IsWeight W) (ht : 0 ≤ t) (j : ℕ) :
    total (weightedExcess p W (s.value j)) t ≤
      Real.exp t * ((1-cOne p c / 4)^j * maxMass (total (weightedExcess p W w₀))) :=
  ((s.valid j).upper.total_le hp hW ht).trans
    (mul_le_mul_of_nonneg_left (s.valid j).bound (Real.exp_pos t).le)

theorem WeightedCorrectionSequence.bounded (hW : IsWeight W) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : 0 ≤ t) (j : ℕ) :
    total (weightedExcess p W (s.value j)) t ≤ Real.exp t * maxMass (total (weightedExcess p W w₀)) := by
  have hpow : (1-cOne p c / 4)^j ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hθ'.le) (sub_le_self _ hθ.le)
  exact (s.geometric hW ht j).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (s.initial.mass_nonneg hp hW) hpow) (Real.exp_pos t).le)

def IsWeightedSupersolution.errorLp (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) (hW : IsWeight W) (ht : 0 ≤ t) :
    Lp ℝ 1 (volume : Measure (Space n)) :=
  (memLp_one_iff_integrable.mpr (slice_integrable (weightedExcess_continuous hp hW hw.regular)
    (hw.outside hp) ht)).toLp (fun x => weightedExcess p W w (t,x))

theorem IsWeightedSupersolution.errorLp_norm (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) (hW : IsWeight W)
    (ht : 0 ≤ t) :
    ‖hw.errorLp hp hW ht‖ = total (weightedExcess p W w) t := by
  have hi := slice_integrable (weightedExcess_continuous hp hW hw.regular) (hw.outside hp) ht
  rw [errorLp, Lp.norm_toLp, toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.1, total]
  exact integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (hw.pos t ht x))

theorem WeightedCorrectionSequence.geomres (hW : IsWeight W) (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖(s.valid j).upper.errorLp hp hW ht‖ ≤ Real.exp T * maxMass (total (weightedExcess p W (s.value j))) ∧
    Real.exp T * maxMass (total (weightedExcess p W (s.value j))) ≤
      Real.exp T * ((1 - cOne p c / 4)^j * maxMass (total (weightedExcess p W w₀))) := by
  have hw := (s.valid j).upper
  rw [IsWeightedSupersolution.errorLp_norm]
  exact ⟨(hw.total_le hp hW ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) (hw.mass_nonneg hp hW)),
    mul_le_mul_of_nonneg_left (s.valid j).bound (Real.exp_pos T).le⟩

end Strauss.High.Grid
end
