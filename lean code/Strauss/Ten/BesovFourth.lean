module

public import Strauss.Ten.Biharmonic

/-! The W^{4,r} to Besov estimate of §5.1, with the positive-band geometric series starting at one. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Finset
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ}

def fourthTail (σ : ℝ) : ℝ≥0∞ :=
  (∑' j : ℕ, ENNReal.ofReal (dyadic (-(4-σ)) (j+1) ^ 2)) ^ (2:ℝ)⁻¹

theorem fourthTail_sq (σ : ℝ) :
    fourthTail σ ^ 2 = ∑' j : ℕ, ENNReal.ofReal (dyadic (-(4-σ)) (j+1) ^ 2) := by
  rw [fourthTail, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

theorem fourthTail_ne_top (hs : σ < 4) : fourthTail σ ≠ ⊤ := by
  have h := (hasSum_dyadic_inv_sq (sub_pos.mpr hs)).summable
  simp only [Real.rpow_two] at h
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ((summable_nat_add_iff 1).mpr h).tsum_ofReal_lt_top.ne

theorem blockSquare_zero_le (σ : ℝ) (ht : r ≠ ⊤) (f : SpatialLp n r) :
    blockSquare σ ht f 0 ≤ (ENNReal.ofReal (kernelBound n) * ‖f‖ₑ) ^ 2 := by
  rw [blockSquare, show dyadic σ 0 = 1 by simp [dyadic], one_pow, ENNReal.ofReal_one, one_mul]
  refine pow_le_pow_left₀ bot_le ?_ 2
  simpa only [ENNReal.ofReal_mul (kernelBound_nonneg n), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (norm_blockLp_le ht 0 f)

theorem blockSquare_biharmonic (σ : ℝ) (ht : r ≠ ⊤) (j : ℕ) {f g : SpatialLp n r}
    (hg : Δ (Δ (f : 𝓢'(Space n, ℂ))) = (g : 𝓢'(Space n, ℂ))) :
    blockSquare σ ht f (j+1) ≤ ENNReal.ofReal (dyadic (-(4-σ)) (j+1) ^ 2) *
       (ENNReal.ofReal (annulusBound n) * ‖g‖ₑ) ^ 2 := by
  rw [blockSquare, ENNReal.ofReal_pow (dyadic_pos _ _).le,
    ENNReal.ofReal_pow (dyadic_pos _ _).le, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ bot_le ?_ 2
  have h := mul_le_mul_of_nonneg_left (norm_blockLp_biharmonic ht j hg) (dyadic_pos σ (j+1)).le
  have he : dyadic σ (j+1) * (annulusBound n * dyadic (-4) (j+1) * ‖g‖) =
      dyadic (-(4-σ)) (j+1) * (annulusBound n * ‖g‖) := by
    rw [show -(4-σ) = σ + -4 by ring, dyadic_add]
    ring
  simpa only [ENNReal.ofReal_mul (dyadic_pos _ _).le,
    ENNReal.ofReal_mul (annulusBound_nonneg n), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (h.trans_eq he)

theorem lpBesov_biharmonic (σ : ℝ) (ht : r ≠ ⊤) {f g : SpatialLp n r}
    (hg : Δ (Δ (f : 𝓢'(Space n, ℂ))) = (g : 𝓢'(Space n, ℂ))) :
    lpBesov σ ht f ≤ ENNReal.ofReal (kernelBound n) * ‖f‖ₑ +
      fourthTail σ * (ENNReal.ofReal (annulusBound n) * ‖g‖ₑ) := by
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, ← blockSquare_sum,
    ← CompleteLattice.summable.sum_add_tsum_nat_add' (k := 1), Finset.sum_range_one, add_sq]
  refine add_le_add ((blockSquare_zero_le σ ht f).trans le_self_add) ?_
  rw [mul_pow, fourthTail_sq, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun j ↦ blockSquare_biharmonic σ ht j hg

end Strauss.Ten
