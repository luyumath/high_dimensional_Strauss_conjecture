module

public import Strauss.Ten.DiffBernstein
public import Strauss.Ten.Vendor.TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-! The step intervals and the two geometric tails of the fourth difference. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- The strict lower endpoint assigns exact powers of two to just one interval. -/
def stepShell (j : ℕ) := Ioc (((2:ℝ)^(j+1))⁻¹) (((2:ℝ)^j)⁻¹)

theorem stepShell_pos {h : ℝ} {j : ℕ} (hh : h ∈ stepShell j) : 0 < h :=
  lt_trans (by positivity : (0 : ℝ) < (2^(j+1))⁻¹) hh.1

theorem stepShell_weight {h : ℝ} {j : ℕ} (hh : h ∈ stepShell j) (σ : ℝ) :
    ENNReal.ofReal (h ^ (-σ)) ≤ ENNReal.ofReal (2 ^ |σ|) * ENNReal.ofReal (dyadic σ j) := by
  have he := TauCeti.rpow_neg_le_two_rpow_abs_mul_two_rpow_mul (k := j) hh.1.le hh.2 σ
  rw [dyadic, mul_comm σ, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal he

theorem stepShell_fourth {h : ℝ} {j : ℕ} (hh : h ∈ stepShell j) :
    ‖h‖ₑ ^ 4 ≤ ENNReal.ofReal (dyadic (-4) j) := by
  have hp := stepShell_pos hh
  rw [Real.eNorm_of_nonneg hp.le, ← ENNReal.ofReal_pow hp.le, dyadic_neg, dyadic_eq,
    Real.rpow_ofNat, ← inv_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp.le hh.2 _)

theorem stepShell_min {h : ℝ} {j : ℕ} (hh : h ∈ stepShell j) (ℓ : ℕ) (A a : ℝ≥0∞) :
    min (16 * a) (‖h‖ₑ ^ 4 * (A * ENNReal.ofReal (dyadic 4 ℓ)) * a) ≤
      max 16 A * ENNReal.ofReal (sliceFactor j ℓ) * a := by
  by_cases hj : j ≤ ℓ
  · rw [sliceFactor, ite_eq_left hj, ENNReal.ofReal_one, mul_one]
    exact (min_le_left _ _).trans (mul_le_mul_left (le_max_left _ _) _)
  rw [sliceFactor, ite_eq_right hj, ENNReal.ofReal_mul (dyadic_pos _ _).le]
  refine (min_le_right _ _).trans (mul_le_mul_left ?_ _)
  rw [mul_left_comm]
  exact mul_le_mul' (le_max_right _ _) (mul_le_mul_left (stepShell_fourth hh) _)

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem stepShell_diffLp (ht : r ≠ ⊤) (e : Space n) (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SpatialLp n r) (j : ℕ), ∀ h ∈ stepShell j,
      ENNReal.ofReal (h ^ (-σ)) * ‖diffLp r 4 (h • e) u‖ₑ ≤
        C * freqSum σ (fun ℓ ↦ ENNReal.ofReal (dyadic σ ℓ) * ‖blockLp ht ℓ u‖ₑ) j := by
  obtain ⟨A,hA,ha⟩ := diffLp_block_min ht e
  have hm : max 16 A ≠ ⊤ := (max_lt (by norm_num) (lt_top_iff_ne_top.mpr hA)).ne
  refine ⟨ENNReal.ofReal (2 ^ |σ|) * max 16 A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
    fun u j h hh ↦ ?_⟩
  have hd := (eNorm_diffLp_tsum ht 4 (h • e) u).trans (tsum_le_tsum fun ℓ ↦
    (ha ℓ h u).trans (stepShell_min hh ℓ A _))
  refine (mul_le_mul' (stepShell_weight hh σ) hd).trans_eq ?_
  rw [mul_assoc, freqSum_slice_eq σ (fun ℓ ↦ ‖blockLp ht ℓ u‖ₑ), mul_assoc]

end Strauss.Ten
