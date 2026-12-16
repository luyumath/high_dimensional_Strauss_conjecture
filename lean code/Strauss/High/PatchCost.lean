module

public import Strauss.High.PowerIntegral
public import Strauss.High.LinearIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Splitting the four terms in the slice estimate and fixing its coefficient. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}
variable {A D : ℝ}

open Strauss.Weak

theorem patch_cost_eq (hp : 1 < p) (u : SpacetimeTest n) (t L R : ℝ) :
    (∫ x, cost p hp R (u (t,x)) (field u (t,x)) + L^2/R^2*|dt (dt u) (t,x)|) =
    (∫ x, u (t,x)^p) + (∫ x, ‖field u (t,x)‖^q p hp) +
    (∫ x, u (t,x) + L^2*|dt (dt u) (t,x)|) / R^2 := by
  obtain ⟨hpint,hcost⟩ := cost_integrable (R := R) hp (test_slice u t) (field_slice u t)
  obtain ⟨hc,hs⟩ := field_slice u t
  have hq : 0 < q p hp := zero_lt_one.trans (q_bounds hp).1
  have hqint : Integrable (fun x => ‖field u (t,x)‖ ^ q p hp) :=
    (hc.norm.rpow_const fun _ => Or.inr hq.le).integrable_of_hasCompactSupport
      (hs.norm.rpow_const hq.ne')
  have hi := fun v : SpacetimeTest n =>
    (test_slice v t).1.integrable_of_hasCompactSupport (test_slice v t).2 (μ := volume)
  have htt := (hi (dt (dt u))).abs
  rw [integral_add hcost (htt.const_mul _),integral_add (hi u) (htt.const_mul _)]
  have hpq : Integrable (fun x => u (t,x)^p + ‖field u (t,x)‖ ^ q p hp) := hpint.add hqint
  unfold cost
  rw [integral_add hpq ((hi u).div_const (R^2)), integral_add hpint hqint,
    integral_div, integral_const_mul, integral_const_mul]
  ring

def sliceCoeff (n : ℕ) (p : ℝ) (hp : 1 < p) (A D κ : ℝ) : ℝ :=
  profileMoment n A (n-2) p + profileMoment n D (n-1) (q p hp) +
    A*((n : ℝ)*volume.real (Metric.ball (0 : Space n) 1)*((2*κ)^2/2))

theorem sliceCoeff_pos (hn : 0 < n) (hp : 1 < p) (hA : 0 < A) (hD : 0 < D)
    (hκ : 0 < κ) : 0 < sliceCoeff n p hp A D κ := by
  have h := unit_ball_volume_pos n
  exact add_pos_of_nonneg_of_pos (add_nonneg (profileMoment_nonneg n hA _ _)
    (profileMoment_nonneg n hD _ _)) (by positivity)

end Strauss.High.Grid
end
