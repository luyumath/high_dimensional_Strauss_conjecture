module

public import Strauss.High.AnnulusCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The low and high frequency telescoping sums reconstruct every positive radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem cutoff_low (hs : 0 < s) :
    HasSum (fun i : ℕ => annulusCut ((2:ℝ)^i*s)) (1-smoothCut (5/4) (7/4) s) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => annulusCut_nonneg _)]
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hs
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.eventually (eventually_ge_atTop (7/4))] with i hi
  have he := Finset.sum_range_sub (fun l => smoothCut (5/4) (7/4) ((2:ℝ)^l*s)) i
  rw [smoothCut_one (by norm_num) hi, pow_zero, one_mul] at he
  rw [← he]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [annulusCut, pow_succ', mul_assoc]

theorem cutoff_high (s : ℝ) :
    HasSum (fun i : ℕ => annulusCut (((2:ℝ)⁻¹)^(i+1)*s)) (smoothCut (5/4) (7/4) s) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => annulusCut_nonneg _)]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_const s
  rw [zero_mul] at hp
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 5/4))] with i hi
  have he := Finset.sum_range_sub' (fun l => smoothCut (5/4) (7/4) (((2:ℝ)⁻¹)^l*s)) i
  rw [smoothCut_zero _ (le_of_lt hi), pow_zero, one_mul, sub_zero] at he
  rw [← he]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [annulusCut, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

theorem annulus_partition (hs : 0 < s) :
    HasSum (fun j : ℤ => annulusCut ((2:ℝ)^(-j)*s)) 1 := by
  refine (Equiv.neg ℤ).hasSum_iff.mp ?_
  rw [← sub_add_cancel 1 (smoothCut (5/4) (7/4) s)]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine (cutoff_low hs).congr_fun fun i => ?_
    change annulusCut ((2:ℝ)^(- -(i:ℤ))*s) = _
    rw [neg_neg, zpow_natCast]
  · refine (cutoff_high s).congr_fun fun i => ?_
    change annulusCut ((2:ℝ)^(- - -((i:ℤ)+1))*s) = _
    rw [neg_neg, zpow_neg, ← Nat.cast_succ, zpow_natCast, inv_pow]

end Strauss.High.Grid
end
