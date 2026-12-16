module

public import Strauss.High.Choice

/-! Integrability on each slice of a finite sum of compactly supported patches. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {V : Type*} [NormedAddCommGroup V] {n : ℕ} {p R : ℝ}

theorem sum_compact {ι : Type*} {s : Finset ι} {u : ι → Space n → V}
    (hc : ∀ i ∈ s, Continuous (u i) ∧ HasCompactSupport (u i)) :
    Continuous (fun x => ∑ i ∈ s, u i x) ∧ HasCompactSupport (fun x => ∑ i ∈ s, u i x) := by
  classical
  refine ⟨continuous_finsetSum s (fun i hi => (hc i hi).1), ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hc i (Finset.mem_insert_self i s)).2.add
      (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

theorem cost_integrable (hp : 1 < p) {a : Space n → ℝ} {g : Space n → V}
    (ha : Continuous a ∧ HasCompactSupport a) (hg : Continuous g ∧ HasCompactSupport g) :
    Integrable (fun x => a x ^ p) ∧ Integrable (fun x => cost p hp R (a x) (g x)) := by
  have hp' : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q p hp := zero_lt_one.trans (q_bounds hp).1
  have hi : Integrable (fun x => a x ^ p) :=
    (ha.1.rpow_const fun _ => Or.inr hp'.le).integrable_of_hasCompactSupport
      (ha.2.rpow_const hp'.ne')
  have hj : Integrable (fun x => ‖g x‖ ^ q p hp) :=
    (hg.1.norm.rpow_const fun _ => Or.inr hq.le).integrable_of_hasCompactSupport
      (hg.2.norm.rpow_const hq.ne')
  exact ⟨hi, (hi.add hj).add ((ha.1.integrable_of_hasCompactSupport ha.2).div_const (R^2))⟩

end Strauss.High.Grid
end
