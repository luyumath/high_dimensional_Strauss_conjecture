module

public import Strauss.High.ConeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted spatial integrals of the increments on time slices. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}
variable {V : Type*} [NormedAddCommGroup V] {W : ℝ × Space n → ℝ}


def weightedCost (p : ℝ) (hp : 1 < p) (w σ u : ℝ) (g : V) : ℝ :=
  w * u^p + w^(1/(p+1)) * ‖g‖^(q p hp) + u / σ^2

theorem weight_slice (hW : IsWeight W) (ht : 0 ≤ t) :
    Continuous (fun x : Space n => W (t,x)) :=
  hW.1.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

theorem weightedCost_integrable (hp : 1 < p) (hW : IsWeight W) (ht : 0 ≤ t)
    {u : Space n → ℝ} {g : Space n → V}
    (hu : Continuous u ∧ HasCompactSupport u) (hg : Continuous g ∧ HasCompactSupport g) :
    Integrable (fun x => W (t,x) * u x ^ p) ∧
    Integrable (fun x => weightedCost p hp (W (t,x)) σ (u x) (g x)) := by
  have hp' : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q p hp := zero_lt_one.trans (q_bounds hp).1
  have hc := weight_slice hW ht
  have hi : Integrable (fun x => W (t,x) * u x ^ p) :=
    (hc.mul (hu.1.rpow_const fun _ => Or.inr hp'.le)).integrable_of_hasCompactSupport
      (hu.2.rpow_const hp'.ne').mul_left
  have hj : Integrable (fun x => W (t,x)^(1/(p+1)) * ‖g x‖^(q p hp)) :=
    ((hc.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 1/(p+1)))).mul
      (hg.1.norm.rpow_const fun _ => Or.inr hq.le)).integrable_of_hasCompactSupport
      (hg.2.norm.rpow_const hq.ne').mul_left
  exact ⟨hi, (hi.add hj).add ((hu.1.integrable_of_hasCompactSupport hu.2).div_const _)⟩

theorem unweight_point (hp : 1 < p) (hw : w ∈ Ioc (0:ℝ) 1) (hA : A ≤ w)
    {u : ℝ} (hu : 0 ≤ u) (g : V) (σ : ℝ) :
    A * cost p hp σ u g ≤ weightedCost p hp w σ u g := by
  unfold cost weightedCost
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
    (mul_le_mul_of_nonneg_right (hA.trans (fractional_weight hp hw).1) (by positivity)))
    (mul_le_of_le_one_left (by positivity) (hA.trans hw.2))

end Strauss.High.Grid
end
