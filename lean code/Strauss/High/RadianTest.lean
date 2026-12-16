module

public import Strauss.High.DecayFromRays
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Schwartz transforms of the smooth real compactly supported data. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


def testSchwartz (f : SpatialTest n) : 𝓢(Space n, ℂ) :=
  (f.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.contDiff)

def dataSpectrum (f : SpatialTest n) : 𝓢(Space n, ℂ) :=
  let S := (LinearEquiv.smulOfNeZero ℝ (Space n) (2*Real.pi)⁻¹ (by positivity)).toContinuousLinearEquiv
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ S (𝓕 (testSchwartz f))

theorem dataSpectrum_apply (f : SpatialTest n) (ξ : Space n) :
    dataSpectrum f ξ = forwardRadian (fun x => (f x : ℂ)) ξ := by
  have he := forwardRadian_eq (fun x => (f x : ℂ)) ((2*Real.pi)⁻¹ • ξ)
  rw [smul_inv_smul₀ (by positivity : (2*Real.pi:ℝ) ≠ 0)] at he
  exact he.symm

end Strauss.High.Grid
end
