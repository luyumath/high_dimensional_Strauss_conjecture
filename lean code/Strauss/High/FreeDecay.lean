module

public import Strauss.High.WaveRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay for the Fourier solution with the finite propagation property. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap RealInnerProductSpace
variable {n k D : ℕ} {N t r R : ℝ} {x : Space n} {F G : 𝓢(Space n, ℂ)}
variable {s : ℂ} {j : ℤ}
variable {f g : SpatialTest n} {V : ℝ × Space n → ℝ}


theorem free_decay_of_formula (hn : 11 ≤ n) (f g : SpatialTest n)
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → V (t,x) = 0)
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) x =
      (V (t,x) : ℂ)) :
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ) := by
  obtain ⟨A,hA,ha⟩ := data_ray_representation (by omega : 2 ≤ n) f g n (2*n+1)
  have hk : 2*m n < (n:ℝ) := by unfold m; linarith
  have hd : 2*m n+(n:ℝ)+1 < ((2*n+1:ℕ):ℝ) := by
    unfold m
    push_cast
    linarith
  exact free_decay_of_rays hn hk hd hA hs
    (fun t _ => waveSpectrum_integrable _ _ t) hv (fun t _ => ha t)

theorem zero_of_free_formula
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) x =
      (V (t,x) : ℂ)) (hf : f = 0) (hg : g = 0) :
    ∀ t ≥ 0, ∀ x, V (t,x) = 0 := by
  intro t ht x
  apply Complex.ofReal_eq_zero.mp
  rw [← hv t ht x, hf, hg]
  simp [inverseRadian, waveSpectrum, dataSpectrum_apply, forwardRadian]

end Strauss.High.Grid
end
