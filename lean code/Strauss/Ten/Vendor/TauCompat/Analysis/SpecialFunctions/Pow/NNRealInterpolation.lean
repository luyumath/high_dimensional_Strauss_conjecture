-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T36 d91980bdc255e6e50506be147ad9bcb88eb9fcc0. See SourceParts.csv.
-- Modified from TauCeti d91980b, TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean (a4530a9f5d77dca44c5cb78cbbc86ed694f21af4).
-- Only the three power lemmas for duality and intermediate exponents. Excludes the duplicate theorem in ApproximationSpaces.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Strauss.Ten.Vendor.TauCeti.Analysis.SpecialFunctions.Pow.Real
public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  rcases eq_or_ne X 0 with hX0 | hX0
  · simp [hX0]
  have hXr : X ^ r = X ^ (r - 1) * X := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [rpow_add _ _ hX0 hX, rpow_one]
  have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
  rw [hXr, mul_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- A nonpositive real power is antitone on `ℝ≥0∞`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`. -/
theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
  rw [rpow_neg, rpow_neg]
  exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)

/-- Since `a ^ p = a ^ (p - q) * a ^ q` for `a ≠ 0, ∞`, a bound `a ^ (p - q) ≤ b ^ (p - q)` gives
`a ^ p ≤ b ^ (p - q) * a ^ q`, trading the power `p` of `a` for the power `q`. For `0 < p` the
case `a = 0` holds trivially, so only `a ≠ ∞` is assumed. -/
theorem rpow_le_rpow_sub_mul_rpow {a b : ℝ≥0∞} {p q : ℝ} (hp : 0 < p) (ha : a ≠ ∞)
    (h : a ^ (p - q) ≤ b ^ (p - q)) : a ^ p ≤ b ^ (p - q) * a ^ q := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_rpow_of_pos hp]
    exact zero_le
  rw [← sub_add_cancel p q, rpow_add _ _ ha0 ha, add_sub_cancel_right]
  gcongr

end ENNReal
