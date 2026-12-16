module

public import Strauss.High.WeightedMoments
public import Strauss.High.Unweight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison on the forward cone, after fixing the entire sequence. -/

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

theorem WeightedCorrectionSequence.patch_in_cone (ht : 0 ≤ t) (j : ℕ)
    (x : Space n) (hx : (t,x) ∈ tsupport (s.patch j)) : ‖x‖ ≤ t+r := by
  have he : 0 < weightedExcess p (weight a b) (s.value j) (t,x) := ((s.control j).supp hx).2
  exact le_of_not_gt fun h => he.ne' ((s.valid j).upper.outside hp t ht x h)

theorem WeightedCorrectionSequence.timeincrement (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : 0 < σ) (hC : 0 < C)
    (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ^ p +
      ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ^ q p hp +
      ‖compactLp _ (test_slice (s.patch j) t) 1‖ / σ^2 ≤
        (minimumWeight a b r T)⁻¹ * (3^p * C) * (Real.exp T * ((1 - cOne p c / 4)^j * maxMass (total (weightedExcess p (weight a b) w₀)))) := by
  have hW := isWeight_weight n ha hb
  have hA := (minimumWeight_mem (R := r) ha hb (ht.trans htT)).1
  have he := (s.geomres hW ht htT j).1.trans (s.geomres hW ht htT j).2
  rw [IsWeightedSupersolution.errorLp_norm] at he
  have hi := (s.fixed_scale hW hσ ht j).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_assoc (minimumWeight a b r T)⁻¹]
  exact (unweight_patch ha hb hp ht htT σ (s.patch j)
    (fun x => (s.control j).pos (t,x)) (s.patch_in_cone ht j)).trans
    (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hA.le))

end Strauss.High.Grid
end
