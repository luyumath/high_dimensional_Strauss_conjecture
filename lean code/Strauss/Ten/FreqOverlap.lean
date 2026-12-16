module

public import Strauss.Ten.PowerSmooth

/-! The low-frequency sums of §5.1 and the finite overlap bound for the omitted blocks. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ}

/-- The cutoff at level N includes block N. -/
def lowSum (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) : SpatialLp n r :=
  ∑ k ∈ range (N+1), blockLp ht k v

theorem lowSum_distrib (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    (lowSum ht N v : 𝓢'(Space n, ℂ)) =
      ∑ k ∈ range (N+1), distribBlock k (v : 𝓢'(Space n, ℂ)) := by
  rw [lowSum, Lp.toTemperedDistribution_sum]
  simp_rw [distribBlock_lp ht]

theorem blockLp_separated (ht : r ≠ ⊤) {j k : ℕ} (h : j+2 ≤ k ∨ k+2 ≤ j)
    (v : SpatialLp n r) : blockLp ht k (blockLp ht j v) = 0 := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_lp, ← distribBlock_lp, distribBlock_separated h,
    ← Lp.toTemperedDistributionCLM_apply, map_zero]

theorem blockLp_lowSum (ht : r ≠ ⊤) (j N : ℕ) (h : j+1 ≤ N) (v : SpatialLp n r) :
    blockLp ht j (lowSum ht N v) = blockLp ht j v := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_lp, lowSum_distrib, distribBlock_partial_sum j _ (by omega),
    distribBlock_lp]

theorem blockLp_sub_lowSum (ht : r ≠ ⊤) (j N : ℕ) (v : SpatialLp n r) :
    blockLp ht j (v - lowSum ht N v) =
      ∑ k ∈ Ico (N+1) (j+N+2), blockLp ht j (blockLp ht k v) := by
  rw [map_sub, sum_Ico_eq_sub _ (by omega), ← map_sum, ← map_sum]
  exact congrArg (fun x ↦ x - blockLp ht j (lowSum ht N v))
    (blockLp_lowSum ht j (j+N+1) (by omega) v).symm

/-- On the possible overlap the two-sided summation kernel loses at most a factor 16. -/
theorem near_sliceFactor (j k : ℕ) (h : j ≤ k+1) :
    1 ≤ 16 * sliceFactor j k := by
  unfold sliceFactor
  split
  · norm_num
  · have he : j = k+1 := by omega
    rw [he, dyadic, dyadic, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    push_cast
    rw [show -4 * ((k:ℝ)+1) + 4*k = -((4:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    norm_num

def tailBlocks (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) (k : ℕ) : ℝ≥0∞ :=
  if N < k then ‖blockLp ht k v‖ₑ else 0

theorem blockLp_tail_le (ht : r ≠ ⊤) (j N : ℕ) (v : SpatialLp n r) :
    ‖blockLp ht j (v - lowSum ht N v)‖ₑ ≤
      ∑' k, ENNReal.ofReal (16 * kernelBound n) * ENNReal.ofReal (sliceFactor j k) *
        tailBlocks ht N v k := by
  rw [blockLp_sub_lowSum]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (sum_le_tsum _))
  intro k hk
  rw [tailBlocks, ite_eq_left (show N < k from (mem_Ico.mp hk).1)]
  by_cases h : k+2 ≤ j
  · rw [blockLp_separated ht (Or.inl h), eNorm_zero]
    exact bot_le
  have hc := kernelBound_nonneg n
  have hh : kernelBound n ≤ 16 * kernelBound n * sliceFactor j k := by
    simpa only [one_mul, mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_right (near_sliceFactor j k (by omega)) hc
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (hc.trans hh)]
  exact ENNReal.ofReal_le_ofReal ((norm_blockLp_le ht j _).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))

end Strauss.Ten
