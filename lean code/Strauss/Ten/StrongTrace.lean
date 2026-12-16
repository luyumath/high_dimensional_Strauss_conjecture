module

public import Strauss.Ten.TraceBound
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.StrongEquation

/-! Second derivative on smooth approximants and the distributional Laplacian used in 5.A11. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}
variable {F : ℝ → L2 n}

variable {H : ℝ → L2 n} {u v g h : L2 n}

def HasLap (u h : L2 n) : Prop :=
  Δ (u : 𝓢'(Space n, ℂ)) = (h : 𝓢'(Space n, ℂ))

theorem hasLap_zero : HasLap (0 : L2 n) 0 := by
  rw [HasLap,Lp.toTemperedDistribution_zero,← TemperedDistribution.laplacianCLM_apply,map_zero]

theorem hasLap_schwartz (φ : 𝓢(Space n, ℂ)) :
    HasLap (φ.toLp 2 volume) ((Δ φ).toLp 2 volume) := by
  simp [HasLap]

theorem HasLap.symmetry (hu : HasLap u g) (hv : HasLap v h) :
    inner ℂ g v = inner ℂ u h := by
  rw [← Lp.inner_fourier_eq,← Lp.inner_fourier_eq u,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.laplacian_toTemperedDistribution_eq_iff u g).mp hu,
    (Lp.laplacian_toTemperedDistribution_eq_iff v h).mp hv] with η he he'
  rw [he,he',inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem velocity_derivative (hF : Continuous F) (hH : Continuous H)
    (hΔ : ∀ τ, HasLap (F τ) (H τ)) (t : ℝ) :
    HasDerivAt (duhamelVelocity F) (F t + duhamel H t) t := by
  rw [duhamel_def]
  exact hasDerivAt_integral_waveCosPropagator_sub hF hH hΔ t

theorem duhamel_laplacian (hF : IntervalIntegrable F volume 0 t)
    (hH : IntervalIntegrable H volume 0 t)
    (hΔ : ∀ᵐ τ, τ ∈ uIoc (0:ℝ) t → HasLap (F τ) (H τ)) :
    HasLap (duhamel F t) (duhamel H t) := by
  rw [duhamel_def,duhamel_def]
  exact laplacian_integral_waveSinPropagator_sub hF hH hΔ

theorem duhamel_strong (hF : Continuous F) (hH : Continuous H)
    (hΔ : ∀ τ, HasLap (F τ) (H τ)) (J : Set ℝ) :
    IsWaveSolutionOn (duhamel F) (duhamelVelocity F) (fun t ↦ F t + duhamel H t) F J := by
  have h := isWaveSolutionOn_waveDuhamelSolution
    (show Δ ((0 : L2 n) : 𝓢'(Space n, ℂ)) = ((0 : L2 n) : 𝓢'(Space n, ℂ)) from hasLap_zero)
    hasLap_zero hF hH hΔ J
  simp only [map_zero,zero_add] at h
  simp_rw [duhamel_def H]
  exact h

end Strauss.Ten
