module

public import Strauss.High.AmplitudeScale
public import Strauss.High.RadianTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two radial amplitudes of the free wave in polar coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


def waveAmplitude (F G : 𝓢(Space n, ℂ)) (s : ℂ) (N : ℝ)
    (y : sphere (0 : Space n) 1) (r : ℝ) : ℂ :=
  let c := (↑(((2*Real.pi)^n : ℝ)⁻¹) : ℂ) / 2
  (c * (N:ℂ)^n) * cutSpectrum F (n-1) N y r +
    (c * s * (N:ℂ)^(n-1)) * cutSpectrum G (n-2) N y r

theorem waveAmplitude_bound (hn : 2 ≤ n) (F G : 𝓢(Space n, ℂ)) (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → ∀ s : ℂ, ‖s‖ = 1 →
      RayBounds k (C * N^(2*m n) * (1+N)^(-(D:ℝ))) (waveAmplitude F G s N) := by
  obtain ⟨A, hA, hF⟩ := cutSpectrum_bound F (n-1) k (D+1)
  obtain ⟨B, hB, hG⟩ := cutSpectrum_bound G (n-2) k D
  let c := (↑(((2*Real.pi)^n : ℝ)⁻¹) : ℂ) / 2
  refine ⟨‖c‖*A + ‖c‖*B, by positivity, ?_⟩
  intro N hN s hs
  exact (hF N hN).linear (hG N hN)
    (amplitude_scale (n := n) (by omega) hN hA D B hs c)

theorem data_amplitudes (hn : 2 ≤ n) (f g : SpatialTest n) (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 < N →
      let A := C * N^(2*m n) * (1+N)^(-(D:ℝ))
      RayBounds k A (waveAmplitude (dataSpectrum f) (dataSpectrum g) (-Complex.I) N) ∧
      RayBounds k A (waveAmplitude (dataSpectrum f) (dataSpectrum g) Complex.I N) := by
  obtain ⟨C, hC, hb⟩ := waveAmplitude_bound hn (dataSpectrum f) (dataSpectrum g) k D
  exact ⟨C, hC, fun N hN => ⟨hb N hN.le _ (by rw [norm_neg, Complex.norm_I]),
    hb N hN.le _ Complex.norm_I⟩⟩

end Strauss.High.Grid
end
