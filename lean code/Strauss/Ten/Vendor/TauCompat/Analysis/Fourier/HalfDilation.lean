-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e TauCeti/Analysis/PDE/Wave/Scaling.lean (2aeef813b5cd3cc4a94b58fe4957a894be6912cd).
-- Lines 67-108 with adjusted imports and the 4.36 real dilation API.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Strauss.Ten.Vendor.TauCompat.Analysis.Fourier.PhaseDilation
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.HalfWave

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Module Filter

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase `2π ‖ξ‖` of the half-wave propagator is positively homogeneous of degree `1`. -/
private theorem sqrtNegLaplacianSymbol_smul_of_pos (c : ℝ) (hc : 0 < c) (ξ : E) :
    sqrtNegLaplacianSymbol (c • ξ) = c ^ 1 * sqrtNegLaplacianSymbol ξ := by
  rw [sqrtNegLaplacianSymbol_smul, abs_of_pos hc, pow_one]

/-- **The scaling law of the half-wave equation.** If `u(x, t)` solves `∂ₜu = iDu`, so does
`u(x / r, t / r)`. For the propagator `W₊(t) = exp(itD)` and the normalized dilation
`D_r f = r ^ (-n/2) • f (r⁻¹ • ·)` of `L²`, this reads `W₊(t) (D_r f) = D_r (W₊(t / r) f)`. -/
theorem halfWavePropagator_dilateLp {r : ℝ} (hr : 0 < r) (t : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    halfWavePropagator F t (dilateLp volume 2 r hr f) =
      dilateLp volume 2 r hr (halfWavePropagator F (t / r) f) := by
  rw [halfWavePropagator_def, halfWavePropagator_def,
    phasePropagator_dilateLp sqrtNegLaplacianSymbol_smul_of_pos hr, pow_one]

/-- **Scaling of the Strichartz norms of the half-wave propagator.** For `q ≠ 0`, dilating the
datum by `l` multiplies the mixed norm `‖W₊(t) f‖_{L^q_t L^r_x}`, `t ∈ ℝ`, by
`l ^ (n/r - n/2 + 1/q)`, where `n / r` and `1 / q` are `n / r.toReal` and `1 / q.toReal`, which are
`0` for an infinite exponent. This is the case `k = 1` of
`TauCeti.eLpNorm_eLpNorm_phasePropagator_dilateLp`. -/
theorem eLpNorm_eLpNorm_halfWavePropagator_dilateLp {l : ℝ} (hl : 0 < l)
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} (hq : q ≠ 0) (r : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm (halfWavePropagator F t (dilateLp volume 2 l hl f)) r volume) q
        volume =
      ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2 + 1 / q.toReal)) *
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator F t f) r volume) q volume := by
  simpa only [halfWavePropagator_def, Nat.cast_one] using
    eLpNorm_eLpNorm_phasePropagator_dilateLp sqrtNegLaplacianSymbol_smul_of_pos hl f hq r

end TauCeti
