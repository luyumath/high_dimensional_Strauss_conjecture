module

public import Strauss.High.WaveAmplitude
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation by a positive frequency and integration in polar coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}


theorem scaled_polar (hn : 0 < n) (hN : 0 < N) {f : Space n → ℂ} (hf : Integrable f) :
    (∫ ξ, f ξ) = N^n • ∫ y : sphere (0 : Space n) 1, (∫ r in Ioi (0:ℝ),
      r^(n-1) • f (N • (r • (y : Space n)))) ∂(volume : Measure (Space n)).toSphere := by
  let : NeZero n := ⟨hn.ne'⟩
  have he := Measure.integral_comp_smul_of_nonneg volume f N (hR := hN.le)
  have hp := TauCeti.integral_eq_integral_toSphere_integral_Ioi _ (hf.comp_smul hN.ne')
  rw [show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin] at he hp
  rw [← hp, he, smul_inv_smul₀ (pow_ne_zero n hN.ne')]

theorem inverseRadian_polar (hn : 0 < n) (hN : 0 < N)
    {f : Space n → ℂ} (hf : Integrable f) (x : Space n) :
    inverseRadian f x = ∫ y : sphere (0 : Space n) 1, (∫ r in Ioi (0:ℝ),
      ((2*Real.pi)^n : ℝ)⁻¹ • N^n • r^(n-1) •
        (inversePhase x (N • (r • (y : Space n))) * f (N • (r • (y : Space n)))))
        ∂(volume : Measure (Space n)).toSphere := by
  rw [inverseRadian, scaled_polar hn hN (inversePhase_integrable hf x)]
  simp only [integral_smul]

end Strauss.High.Grid
end
