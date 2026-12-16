module

public import Strauss.High.BaseComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linearity of the wave operator on the closed forward half-space. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem forwardD_smul (c : ℝ) (u : ℝ × Space n → ℝ) (v : ℝ × Space n) :
    EqOn (forwardD v (c • u)) (c • forwardD v u) (forwardDomain n) := by
  intro z hz
  unfold forwardD
  rw [fderivWithin_const_smul_field c (forward_unique n z hz)]
  rfl

theorem forwardD_twice_smul (c : ℝ) (u : ℝ × Space n → ℝ) (v : ℝ × Space n) :
    EqOn (forwardD v (forwardD v (c • u)))
      (c • forwardD v (forwardD v u)) (forwardDomain n) :=
  (forwardD_congr v (forwardD_smul c u v)).trans (forwardD_smul c _ v)

theorem forwardWave_smul (c : ℝ) (u : ℝ × Space n → ℝ) :
    EqOn (forwardWave (c • u)) (c • forwardWave u) (forwardDomain n) := by
  intro z hz
  have hv (v : ℝ × Space n) := forwardD_twice_smul c u v hz
  simp only [forwardWave, hv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]

theorem forwardWave_lin (c d : ℝ) (hu : ContDiffOn ℝ 2 u (forwardDomain n))
    (hk : ContDiffOn ℝ 2 k (forwardDomain n)) (hz : z ∈ forwardDomain n) :
    forwardWave (c • u + d • k) z = c * forwardWave u z + d * forwardWave k z := by
  have hu' : ContDiffOn ℝ 2 (c • u) (forwardDomain n) := hu.const_smul c
  have hk' : ContDiffOn ℝ 2 (d • k) (forwardDomain n) := hk.const_smul d
  rw [forwardWave_add hu' hk' hz, Pi.add_apply,
    forwardWave_smul c u hz, forwardWave_smul d k hz]
  rfl

end Strauss.High.Grid
end
