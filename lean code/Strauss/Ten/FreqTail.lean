module

public import Strauss.Ten.FreqOverlap

/-! The exact weighted square tail of the Besov norm and convergence of the partial sums. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ}

def blockSquare (σ : ℝ) (ht : r ≠ ⊤) (v : SpatialLp n r) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (dyadic σ k ^ 2) * ‖blockLp ht k v‖ₑ ^ 2

theorem blockSquare_sum (σ : ℝ) (ht : r ≠ ⊤) (v : SpatialLp n r) :
    ∑' k, blockSquare σ ht v k = lpBesov σ ht v ^ 2 :=
  (eFreqNorm_sq σ (fun j ↦ ‖blockLp ht j v‖ₑ)).symm

theorem tailBlocks_sq (σ : ℝ) (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    eFreqNorm σ (tailBlocks ht N v) ^ 2 = ∑' k, blockSquare σ ht v (k+(N+1)) := by
  rw [eFreqNorm_sq, ← CompleteLattice.summable.sum_add_tsum_nat_add' (k := N+1)]
  have hz : ∑ k ∈ range (N+1), ENNReal.ofReal (dyadic σ k ^ 2) * tailBlocks ht N v k ^ 2 = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have := mem_range.mp hk
    simp [tailBlocks, show ¬ N < k by omega]
  rw [hz, zero_add]
  exact tsum_congr fun k ↦ by
    rw [blockSquare, tailBlocks, ite_eq_left (by omega)]

theorem lowSum_error_sq (hs : 0 < σ) (hs' : σ < 4) (ht : r ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : SpatialLp n r) (N : ℕ),
      lpBesov σ ht (v - lowSum ht N v) ^ 2 ≤ C * ∑' k, blockSquare σ ht v (k+(N+1)) := by
  let A := ENNReal.ofReal (16 * kernelBound n)
  let B := ENNReal.ofReal (freqConst σ)
  refine ⟨(A * B)^2, ENNReal.pow_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),fun v N ↦ ?_⟩
  have hb := eFreqNorm_slice_le hs hs' (tailBlocks ht N v)
    (fun j ↦ ‖blockLp ht j (v - lowSum ht N v)‖ₑ) A (fun j ↦ blockLp_tail_le ht j N v)
  rw [← tailBlocks_sq, ← mul_pow]
  exact pow_le_pow_left₀ bot_le hb 2

theorem tendsto_blockSquare_tail (ht : r ≠ ⊤) (v : SpatialLp n r)
    (hv : lpBesov σ ht v < ⊤) :
    Tendsto (fun N ↦ ∑' k, blockSquare σ ht v (k+(N+1))) atTop (𝓝 0) :=
  (ENNReal.tendsto_sum_nat_add (blockSquare σ ht v)
    (by rw [blockSquare_sum]; exact ENNReal.pow_ne_top hv.ne)).comp (tendsto_add_atTop_nat 1)

theorem tendsto_enorm_of_sq {α : Type*} {l : Filter α} {a : α → ℝ≥0∞}
    (ha : Tendsto (fun i ↦ a i ^ 2) l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  have h := (ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹) |>.tendsto (0:ℝ≥0∞)).comp ha
  simpa only [Function.comp_def, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] using h

theorem tendsto_lowSum_error (hs : 0 < σ) (hs' : σ < 4) (ht : r ≠ ⊤) (v : SpatialLp n r)
    (hv : lpBesov σ ht v < ⊤) :
    Tendsto (fun N ↦ lpBesov σ ht (v - lowSum ht N v)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := lowSum_error_sq (n := n) hs hs' ht
  have hh := ENNReal.Tendsto.const_mul (tendsto_blockSquare_tail ht v hv) (Or.inr hC)
  rw [mul_zero] at hh
  exact tendsto_enorm_of_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hh (fun _ ↦ bot_le) (h v))

end Strauss.Ten
