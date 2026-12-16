module

public import Strauss.Ten.SourceDense

/-! The smooth approximants have a continuous L² Laplacian and solve the strong equation. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti Set LineDeriv

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ}
variable {Φ Ψ : ℝ → 𝓢(Space n, ℂ)}

def sourceLap (Φ : ℝ → 𝓢(Space n, ℂ)) (t : ℝ) : L2 n :=
  (Δ (Φ t)).toLp 2 volume

theorem sourceCurve_laplacian (Φ : ℝ → 𝓢(Space n, ℂ)) (t : ℝ) :
    HasLap (sourceCurve Φ t) (sourceLap Φ t) :=
  hasLap_schwartz (Φ t)

theorem CompactSource.continuous_curve (hΦ : CompactSource Φ) :
    Continuous (sourceCurve Φ) :=
  SchwartzMap.continuous_toLp.comp hΦ.1

theorem CompactSource.continuous_lap (hΦ : CompactSource Φ) :
    Continuous (sourceLap Φ) :=
  SchwartzMap.continuous_toLp.comp
    ((laplacianCLM ℝ (Space n) 𝓢(Space n, ℂ)).continuous.comp hΦ.1)

theorem CompactSource.continuous_duhamel (hΦ : CompactSource Φ) :
    Continuous (duhamel (sourceCurve Φ)) :=
  continuous_waveDuhamelSolution 0 0 hΦ.continuous_curve

theorem CompactSource.continuous_acceleration (hΦ : CompactSource Φ) :
    Continuous (fun t ↦ sourceCurve Φ t + duhamel (sourceLap Φ) t) :=
  hΦ.continuous_curve.add (continuous_waveDuhamelSolution 0 0 hΦ.continuous_lap)

theorem CompactSource.strong (hΦ : CompactSource Φ) (J : Set ℝ) :
    IsWaveSolutionOn (duhamel (sourceCurve Φ)) (duhamelVelocity (sourceCurve Φ))
      (fun t ↦ sourceCurve Φ t + duhamel (sourceLap Φ) t) (sourceCurve Φ) J :=
  duhamel_strong hΦ.continuous_curve hΦ.continuous_lap (sourceCurve_laplacian Φ) J

end Strauss.Ten
