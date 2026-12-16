module

public import Strauss.Ten.PowerLine
public import Strauss.Ten.PowerHolder

/-! Pointwise power estimates for the two spatial representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p : ℝ}

theorem powerValue_enorm (hp : 1 ≤ p) (z : ℂ) :
    ‖powerValue p z‖ₑ = ‖z‖ₑ ^ (p-1) * ‖z‖ₑ := by
  have h : 0 ≤ p := zero_le_one.trans hp
  rw [← ofReal_norm, powerValue, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) h, ofReal_norm]
  simpa only [sub_add_cancel, ENNReal.rpow_one] using
    (ENNReal.rpow_add_of_nonneg (x := ‖z‖ₑ) (p-1) 1 (sub_nonneg.mpr hp) zero_le_one)

theorem powerValue_sub_le (hp : 1 ≤ p) (z w : ℂ) :
    ‖powerValue p z - powerValue p w‖ₑ ≤
      ENNReal.ofReal p * ((‖z‖ₑ + ‖w‖ₑ) ^ (p-1) * ‖z-w‖ₑ) := by
  have hp₀ := zero_le_one.trans hp
  have hm := add_nonneg (norm_nonneg z) (norm_nonneg w)
  have h := Real.norm_rpow_sub_le_on_Icc (M := ‖z‖+‖w‖) hp
    (Set.mem_Icc.mpr ⟨norm_nonneg z,le_add_of_nonneg_right (norm_nonneg w)⟩)
    (Set.mem_Icc.mpr ⟨norm_nonneg w,le_add_of_nonneg_left (norm_nonneg z)⟩)
  have hd := h.trans (mul_le_mul_of_nonneg_left
    (show ‖‖z‖-‖w‖‖ ≤ ‖z-w‖ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le z w)
    (mul_nonneg hp₀ (Real.rpow_nonneg hm _)))
  rw [← ofReal_norm, powerValue, powerValue, ← Complex.ofReal_sub, Complex.norm_real]
  apply (ENNReal.ofReal_le_ofReal hd).trans_eq
  rw [mul_assoc, ENNReal.ofReal_mul hp₀, ENNReal.ofReal_mul (Real.rpow_nonneg hm _),
    ← ENNReal.ofReal_rpow_of_nonneg hm (sub_nonneg.mpr hp),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]

end Strauss.Ten
