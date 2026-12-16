module

public import Strauss.High.ForwardLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The classical residual on the closed time half-line and its exact update. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {w u : ℝ × Space n → ℝ} {z : ℝ × Space n} {p t r : ℝ}

def forwardWave (w : ℝ × Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  forwardD (1,0) (forwardD (1,0) w) z -
    ∑ i : Fin n, forwardD (0,EuclideanSpace.single i 1)
      (forwardD (0,EuclideanSpace.single i 1) w) z

def excess (p : ℝ) (w : ℝ × Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  forwardWave w z - |w z|^p

theorem forwardWave_continuous (hw : ContDiffOn ℝ 2 w (forwardDomain n)) :
    ContinuousOn (forwardWave w) (forwardDomain n) :=
  (forwardD_continuous (forwardD_c1 hw _) _).sub
    (continuousOn_finsetSum _ fun _ _ => forwardD_continuous (forwardD_c1 hw _) _)

theorem excess_continuous (hp : 1 < p) (hw : ContDiffOn ℝ 2 w (forwardDomain n)) :
    ContinuousOn (excess p w) (forwardDomain n) :=
  (forwardWave_continuous hw).sub
    (hw.continuousOn.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp.le))

theorem forwardWave_add (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hu : ContDiffOn ℝ 2 u (forwardDomain n)) :
    EqOn (forwardWave (w+u)) (forwardWave w + forwardWave u) (forwardDomain n) := by
  intro z hz
  have hadd (v : ℝ × Space n) := forwardD_twice_add hw hu v hz
  simp only [Pi.add_apply, forwardWave, hadd, Finset.sum_add_distrib]
  ring

theorem forwardWave_test (ψ : SpacetimeTest n) :
    EqOn (forwardWave ψ) (⇑(Weak.wave ψ)) (forwardDomain n) := by
  intro z hz
  have he (v : ℝ × Space n) := forwardD_twice_test ψ v hz
  simp only [forwardWave, he, Weak.wave, Weak.dt, Weak.dx, FunLike.coe_sub,
    FunLike.coe_sum, Pi.sub_apply, Finset.sum_apply]

theorem excess_add_patch (p : ℝ) (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (ψ : SpacetimeTest n) :
    EqOn (excess p (w+⇑ψ)) (update p (excess p w) w ψ) (forwardDomain n) := by
  intro z hz
  have hψ : ContDiffOn ℝ 2 (⇑ψ) (forwardDomain n) :=
    (ψ.contDiff.of_le (by norm_num)).contDiffOn
  rw [excess, forwardWave_add hw hψ hz, Pi.add_apply, forwardWave_test ψ hz,
    Pi.add_apply, update, excess]
  ring

end Strauss.High.Grid
end
