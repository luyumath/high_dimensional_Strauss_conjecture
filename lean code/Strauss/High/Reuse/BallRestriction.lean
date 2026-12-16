/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted for Lean 4.36.0. Sources at TauCetiProject/TauCeti, revision ad6103861cb942a2d428fa5809705027a3c65a73:
  TauCeti/Data/ENNReal/Inv.lean, lines 172–178
  TauCeti/MeasureTheory/Function/Lp/Exponent.lean, lines 55–87, 93–97
  TauCeti/MeasureTheory/Function/Lp/Restriction.lean, lines 118–138
Only the finite-measure restriction and its dependencies are retained.
Imports, visibility, namespace and local instances were adjusted. See LICENSE.TauCeti.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
noncomputable section

namespace Strauss.High.Grid
namespace Reuse

open MeasureTheory
open scoped ENNReal

open ENNReal in
/-- For `0 < p ≤ q`, the difference `1 / p - 1 / q` of reciprocal exponents is nonnegative (with
`1 / ∞` read as `0`). It is the exponent of the measure factor in the inclusion `L^q ⊆ Lᵖ` on a
finite measure space. -/
theorem one_div_toReal_sub_one_div_toReal_nonneg {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  simpa only [one_div, toReal_inv, sub_nonneg] using
    toReal_mono (inv_ne_top.2 hp) (ENNReal.inv_le_inv.2 hpq)

section Lower

open scoped ENNReal

variable {α 𝕜 F : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
  [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

omit [Fact (1 ≤ q)] in
/-- The norm bound of the inclusion `L^q(ν) → Lᵖ(ν)`, on the underlying class. -/
theorem norm_mk_le (hpq : p ≤ q) (f : Lp F q ν) :
    ‖(⟨f, Lp.antitone hpq f.property⟩ : Lp F p ν)‖ ≤
      (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ := by
  have hc : ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_toReal_sub_one_div_toReal_nonneg
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hpq) (measure_ne_top ν _)
  rw [Lp.norm_def, Lp.norm_def, mul_comm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hc)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f))

section NormedRing

variable [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

variable (𝕜 F) in
/-- The continuous inclusion `L^q(ν) → Lᵖ(ν)` for a finite measure `ν` and `p ≤ q`, with norm at
most `ν(univ) ^ (1/p - 1/q)`; it does not change the underlying almost everywhere equivalence
class. -/
def ofExponentLEL (hpq : p ≤ q) : Lp F q ν →L[𝕜] Lp F p ν :=
  LinearMap.mkContinuous
    { toFun f := ⟨f, Lp.antitone hpq f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal (norm_mk_le hpq)

/-- Lowering the exponent does not change the underlying function. -/
@[simp]
theorem coeFn_ofExponentLEL (hpq : p ≤ q) (f : Lp F q ν) : ⇑(ofExponentLEL 𝕜 F hpq f) = ⇑f :=
  (rfl)

end NormedRing
end Lower

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal

variable {E F 𝕜 : Type*} [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  {μ : Measure E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Restrict an `Lᵖ` class to a finite-measure set and view it as an `L¹` class. -/
def LpToL1RestrictCLM (s : Set E) (hμs : μ s < ∞) :
    Lp F p μ →L[𝕜] Lp F 1 (μ.restrict s) := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  exact (ofExponentLEL (ν := μ.restrict s) 𝕜 F (Fact.out : 1 ≤ p)).comp
    (LpToLpRestrictCLM E F 𝕜 μ p s)

/-- The restricted `L¹` class agrees almost everywhere with the original `Lᵖ` class. -/
theorem LpToL1RestrictCLM_coeFn (s : Set E) (hμs : μ s < ∞)
    (f : Lp F p μ) :
    LpToL1RestrictCLM (𝕜 := 𝕜) s hμs f =ᵐ[μ.restrict s] f := by
  let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  rw [LpToL1RestrictCLM, ContinuousLinearMap.comp_apply, coeFn_ofExponentLEL]
  exact LpToLpRestrictCLM_coeFn 𝕜 s f

end Reuse

end Strauss.High.Grid
end
