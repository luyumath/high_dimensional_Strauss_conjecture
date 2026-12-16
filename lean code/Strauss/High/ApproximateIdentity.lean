module

public import Strauss.High.WaveByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weak identity with an explicit error for a smooth approximate solution. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}

theorem approximate_identity (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hf : ∀ x, w (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x)
    (hT : 0 < T) (hs : ∀ z ∈ tsupport ψ, z.1 < T)
    (hbox : ∀ z ∈ tsupport (Weak.wave ψ), z.1 < T) :
    (∫ z, Weak.residual p W w ψ z ∂spaceTimeMeasure n) = Weak.initialPairing ε f g ψ +
      ∫ t in Icc 0 T, ∫ x, (forwardWave w (t,x) - W (t,x) * |w (t,x)|^p) * ψ (t,x) := by
  have hW' : ContinuousOn W (forwardDomain n) := hW.1.mono fun _ hy => ⟨hy,mem_univ _⟩
  have hc : ContinuousOn (fun z => forwardWave w z - W z * |w z|^p) (forwardDomain n) :=
    (forwardWave_continuous hw).sub
      (hW'.mul (hw.continuousOn.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp'.le)))
  have hi := slab_test_integrable hc ψ T
  have hi₁ := slab_test_integrable hw.continuousOn (Weak.wave ψ) T
  have hi₂ := slab_test_integrable (forwardWave_continuous hw) ψ T
  have hj : Integrable (fun z => w z * Weak.wave ψ z - forwardWave w z * ψ z)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))) := hi₁.sub hi₂
  have he : Weak.residual p W w ψ = (fun z => w z * Weak.wave ψ z - forwardWave w z * ψ z) +
      (fun z => (forwardWave w z - W z * |w z|^p) * ψ z) := by
    ext z
    simp only [Weak.residual,Pi.add_apply]
    ring
  have hr : Integrable (Weak.residual p W w ψ) ((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))) := by
    rw [he]
    exact hj.add hi
  refine (restrict_pair hp' hW (local_power_continuous hw.continuousOn p) ψ hs hbox).trans
    ((integral_prod _ hr).symm.trans ?_)
  rw [he]
  exact (integral_add hj hi).trans (congrArg₂ (· + ·)
    (wave_initial hw hf hg hT hs) (integral_prod _ hi))

end Strauss.High.Grid
end
