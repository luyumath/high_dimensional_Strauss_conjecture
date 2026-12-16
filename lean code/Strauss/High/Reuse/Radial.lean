/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/
/-
Adapted from https://github.com/lean-dojo/PDEAtlas/tree/5937d4df5bc85c1949eb694556b8f5225c31b8e3/PDE/Analysis
Geometry/EuclideanBall.lean, lines 148–150, and Integration/Radial.lean, lines 34–44.
Only unitSphereArea and integral_radial are retained. The module imports and
namespace are local to this project. See LICENSE.PDEAtlas and NOTICE.PDEAtlas.
-/
module

public import PDE.Common.Euclidean
public import Strauss.Space
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Strauss.High.Reuse

/-- The real-valued area of the unit sphere in `ℝ^n`. -/
def unitSphereArea (n : ℕ) : ℝ :=
  ((volume : Measure (ℝ^n)).toSphere Set.univ).toReal

/-- In `ℝ^n`, `n ≥ 1`, `∫ f (|x|) dx = σ ∫₀^∞ r^(n-1) f (r) dr` for every `f : ℝ → ℝ`, with
`σ = unitSphereArea n`. -/
theorem integral_radial (n : ℕ) [Fact (0 < n)] (f : ℝ → ℝ) :
    ∫ x : ℝ^n, f ‖x‖ = unitSphereArea n * ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f r := by
  have : Nonempty (Fin n) := ⟨⟨0, Fact.out⟩⟩
  have hsphere : unitSphereArea n = n * (volume : Measure (ℝ^n)).real (Metric.ball 0 1) := by
    change (volume : Measure (ℝ^n)).toSphere.real univ = _
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  rw [hsphere]
  simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using
    integral_fun_norm_addHaar (volume : Measure (ℝ^n)) f

end Strauss.High.Reuse
end
