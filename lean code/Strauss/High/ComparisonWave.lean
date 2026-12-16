module

public import Strauss.High.ScaledSpectrum
public import Strauss.High.ComparisonTrace
public import PDE.Hyperbolic.Models.Wave.Fourier.Schwartz.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identification of the comparison function in (1.6) with (2.4). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open WaveEquation.Fourier
open scoped SchwartzMap
variable {n : ℕ} {f g : SpatialTest n} {t : ℝ} {x : Space n}

/-- The field V in (1.6), pulled back to the product of time and space. -/
def comparisonWave (f g : SpatialTest n) : ℝ × Space n → ℝ :=
  Complex.reCLM ∘ cauchySolution (testSchwartz f) (testSchwartz g)

theorem comparisonWave_formula (f g : SpatialTest n) (t : ℝ) (x : Space n) :
    inverseRadian (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) x =
      (comparisonWave f g (t,x) : ℂ) := by
  refine (inverseRadian_real (waveSpectrum_conj f g t) x).trans ?_
  rw [spectrum_inversion]
  rfl

theorem comparisonWave_c2 (f g : SpatialTest n) :
    ContDiffOn ℝ 2 (comparisonWave f g) (forwardDomain n) :=
  (Complex.reCLM.contDiff.comp (contDiff_two_cauchySolution _ _)).contDiffOn

theorem comparisonWave_initial (f g : SpatialTest n) (x : Space n) :
    comparisonWave f g (0,x) = f x := by
  rw [comparisonWave, Function.comp_apply, cauchySolution_initial_position]
  rfl

theorem comparisonWave_velocity (f g : SpatialTest n) (x : Space n) :
    derivWithin (fun t => comparisonWave f g (t,x)) time 0 = g x := by
  rw [← forwardD_initial ((comparisonWave_c2 f g).of_le (by norm_num)) x]
  have h := (contDiff_two_cauchySolution (testSchwartz f) (testSchwartz g)).differentiable
    (by norm_num)
  rw [comparisonWave, forwardD_linear h Complex.reCLM (1,0)
    (show (0,x) ∈ forwardDomain n from le_refl (0 : ℝ))]
  exact congrArg Complex.re (cauchySolution_initial_velocity (testSchwartz f) (testSchwartz g) x)

theorem comparisonWave_equation (f g : SpatialTest n) (t : ℝ) (ht : 0 ≤ t) (x : Space n) :
    forwardWave (comparisonWave f g) (t,x) = 0 := by
  have h := cauchySolution_waveTrace (testSchwartz f) (testSchwartz g) (t,x)
  rw [waveTrace_apply] at h
  have h₂ := contDiff_two_cauchySolution (testSchwartz f) (testSchwartz g)
  have he (v : ℝ × Space n) := forwardD_twice_re h₂ v
    (show (t,x) ∈ forwardDomain n from ht)
  simp only [comparisonWave, forwardWave, he]
  simpa only [Complex.sub_re, Complex.re_sum, Complex.zero_re] using congrArg Complex.re h

end Strauss.High.Grid
end
