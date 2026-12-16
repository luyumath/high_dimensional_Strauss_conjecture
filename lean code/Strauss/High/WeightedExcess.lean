module

public import Strauss.High.Supersolution
public import Strauss.Weak.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The excess of a supersolution for a variable coefficient. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ W w : ℝ × Space n → ℝ} {A B C D : ℝ}

def weightedExcess (p : ℝ) (W w : ℝ × Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  forwardWave w z - W z * |w z|^p

theorem weightedExcess_continuous (hp : 1 < p) (hW : IsWeight W)
    (hw : ContDiffOn ℝ 2 w (forwardDomain n)) :
    ContinuousOn (weightedExcess p W w) (forwardDomain n) :=
  (forwardWave_continuous hw).sub
    ((hW.1.mono (fun _ hz => ⟨hz,mem_univ _⟩)).mul
      (hw.continuousOn.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp.le)))

theorem weightedExcess_outside (hp : 1 < p)
    (hs : ∀ s ≥ 0, ∀ x, s+r < ‖x‖ → w (s,x) = 0)
    (ht : 0 ≤ t) (x : Space n) (hx : t+r < ‖x‖) :
    weightedExcess p W w (t,x) = 0 := by
  have h := excess_outside hp hs ht x hx
  rw [excess, hs t ht x hx, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero] at h
  rw [weightedExcess, h, hs t ht x hx, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
    mul_zero, sub_zero]

structure IsWeightedSupersolution (p r : ℝ) (W w : ℝ × Space n → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 w (forwardDomain n)
  cone : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → w (t,x) = 0
  pos : ∀ t ≥ 0, ∀ x, 0 ≤ weightedExcess p W w (t,x)
  initial : ∀ x, weightedExcess p W w (0,x) = 0
  tail : Tendsto (weighted (total (weightedExcess p W w))) atTop (𝓝 0)

theorem IsWeightedSupersolution.outside (hw : IsWeightedSupersolution p r W w) (hp : 1 < p) :
    ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → weightedExcess p W w (t,x) = 0 :=
  fun _ ht x hx => weightedExcess_outside hp hw.cone ht x hx

end Strauss.High.Grid
end
