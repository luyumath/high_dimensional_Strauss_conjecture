module

public import Strauss.High.WavePhases
public import Strauss.High.PolarFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise expansion of the integrand at a positive radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}


def oscillatoryRay (N : ℝ) (z : sphere (0 : Space n) 1 → ℝ)
    (a : sphere (0 : Space n) 1 → ℝ → ℂ)
    (y : sphere (0 : Space n) 1) (r : ℝ) : ℂ :=
  Complex.exp (↑(N*z y*r) * Complex.I) * a y r

theorem frequency_point (hN : 0 < N) (hr : 0 < r) (y : sphere (0 : Space n) 1)
    (x : Space n) :
    ‖N • (r • (y : Space n))‖ = N*r ∧
    ⟪N • (r • (y : Space n)), x⟫ = N*r*⟪x,(y : Space n)⟫ := by
  constructor
  · rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp y.property, mul_one,
      Real.norm_of_nonneg hN.le, Real.norm_of_nonneg hr.le]
  · rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm, mul_assoc]

theorem polar_integrand (hn : 2 ≤ n) (F G : 𝓢(Space n, ℂ)) (j : ℤ)
    (t : ℝ) (x : Space n) (y : sphere (0 : Space n) 1) (hr : 0 < r) :
    let N := (2:ℝ)^j
    let ξ := N • (r • (y : Space n))
    ((2*Real.pi)^n : ℝ)⁻¹ • N^n • r^(n-1) •
      (inversePhase x ξ * annulusPart (waveSpectrum F G t) j ξ) =
    oscillatoryRay N (fun y => ⟪x,(y : Space n)⟫+t) (waveAmplitude F G (-Complex.I) N) y r +
      oscillatoryRay N (fun y => ⟪x,(y : Space n)⟫-t) (waveAmplitude F G Complex.I N) y r := by
  intro N ξ
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨hξ, hip⟩ := frequency_point hN hr y x
  have hq := mul_pos hN hr
  have hz : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ.trans_ne hq.ne')
  have hcut : (2:ℝ)^(-j)*‖ξ‖ = r := by
    rw [zpow_neg, hξ, inv_mul_cancel_left₀ hN.ne']
  have hp := split_wave_phases hq (N*r*⟪x,(y : Space n)⟫) (t*(N*r)) _ _
    (↑(((2*Real.pi)^n : ℝ)⁻¹) : ℂ) (annulusCut r) (F ξ) (G ξ) (polar_velocity_factor hn N r)
  rw [show N*r*⟪x,(y : Space n)⟫+t*(N*r) = N*(⟪x,(y : Space n)⟫+t)*r by ring,
    show N*r*⟪x,(y : Space n)⟫-t*(N*r) = N*(⟪x,(y : Space n)⟫-t)*r by ring] at hp
  change ‖ξ‖ = N*r at hξ
  change ⟪ξ,x⟫ = N*r*⟪x,(y : Space n)⟫ at hip
  rw [annulusPart, hcut, inversePhase, hip, waveSpectrum_of_ne F G t hz, hξ]
  simp only [Complex.real_smul, Complex.ofReal_pow, oscillatoryRay, waveAmplitude,
    cutSpectrum, cutPower, show r • (N • (y : Space n)) = ξ from smul_comm r N _]
  convert hp using 1 <;> ring

end Strauss.High.Grid
end
