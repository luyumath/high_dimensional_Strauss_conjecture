module

public import Strauss.High.Pointwise
public import Strauss.High.Indices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Passage from the one-cylinder integral bound to (strongincr), Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open scoped Classical

variable {V : Type*} [SeminormedAddCommGroup V]
variable {n : ℕ} {L R t p σ C : ℝ} {s : Finset (Index n)}

def cost (p : ℝ) (hp : 1 < p) (R a : ℝ) (g : V) :=
  a ^ p + ‖g‖ ^ q p hp + a / R^2

theorem sum_active {a : Index n → ℝ}
    (hz : ∀ i ∈ s, t ∉ outer L i.1 → a i = 0) :
    ∑ i ∈ active s L t, a i = ∑ i ∈ s, a i :=
  Finset.sum_subset (Finset.filter_subset _ _) fun i hi h =>
    hz i hi fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩)

set_option maxHeartbeats 450000 in
theorem cost_point (hp : 1 < p) (hl : 0 < L) (hr : 0 < R) (hσ : R ≤ σ)
    {x : Space n} {a : Index n → ℝ} {g : Index n → V} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hz : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0 ∧ g i = 0) :
    cost p hp σ (∑ i ∈ s, a i) (∑ i ∈ s, g i) ≤
      (3 : ℝ)^(p-1) * ∑ i ∈ active s L t, cost p hp R (a i) (g i) := by
  have ha' : ∀ i ∈ active s L t, 0 ≤ a i :=
    fun i hi => ha i (Finset.mem_filter.mp hi).1
  have hsum := Finset.sum_nonneg ha
  have hval := pointwise_cost hp.le hl hr (s := s) (g := a) (x := x) (t := t)
    (fun i hi h => (hz i hi h).1)
  have heq : ∑ i ∈ active s L t, ‖a i‖^p = ∑ i ∈ active s L t, a i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [Real.norm_eq_abs, abs_of_nonneg (ha' i hi)]
  rw [Real.norm_eq_abs, abs_of_nonneg hsum, heq] at hval
  have hq := q_bounds hp
  have hgrad := pointwise_cost hq.1.le hl hr (s := s) (g := g) (x := x) (t := t)
    (fun i hi h => (hz i hi h).2)
  have hpow : (3 : ℝ)^(q p hp - 1) ≤ 3^(p-1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hq.2.trans_le (min_le_left _ _)])
  have hgrad' := hgrad.trans (mul_le_mul_of_nonneg_right hpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (g i)) _))
  have hs : ∑ i ∈ active s L t, a i = ∑ i ∈ s, a i :=
    sum_active fun i hi h => (hz i hi fun h' => h h'.1).1
  have hlin : (∑ i ∈ s, a i) / σ^2 ≤ (3 : ℝ)^(p-1) * ∑ i ∈ active s L t, a i / R^2 := by
    rw [← Finset.sum_div,hs]
    exact (div_le_div_of_nonneg_left hsum (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le hσ _)).trans
      (le_mul_of_one_le_left (div_nonneg hsum (sq_nonneg R))
        (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp.le)))
  unfold cost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  exact add_le_add (add_le_add hval hgrad') hlin

set_option maxHeartbeats 550000 in
theorem strong_increment (hp : 1 < p) (hl : 0 < L) (hr : 0 < R) (hσ : R ≤ σ)
    (hC : 0 ≤ C) {D : ℝ} {ξ : Index n → ℝ}
    {a : Index n → Space n → ℝ} {g : Index n → Space n → V}
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hz : ∀ i ∈ s, ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ g i x = 0)
    (hi : ∀ i ∈ s, Integrable (fun x => cost p hp R (a i x) (g i x)))
    (hi' : Integrable (fun x => cost p hp σ (∑ i ∈ s, a i x) (∑ i ∈ s, g i x)))
    (hu : ∀ i ∈ active s L t, (∫ x, cost p hp R (a i x) (g i x)) ≤ C * mass R ξ i)
    (hcount : ∑ i ∈ active s L t, mass R ξ i ≤ 3 * D) :
    (∫ x, cost p hp σ (∑ i ∈ s, a i x) (∑ i ∈ s, g i x)) ≤ 3^p * C * D := by
  let A := active s L t
  have hA : A ⊆ s := Finset.filter_subset _ _
  have hgi := integrable_finsetSum A (fun i h => hi i (hA h))
  have hc : 0 ≤ (3 : ℝ)^(p-1) := by positivity
  calc
    _ ≤ ∫ x, (3 : ℝ)^(p-1) * ∑ i ∈ A, cost p hp R (a i x) (g i x) :=
      integral_mono hi' (hgi.const_mul _) fun x =>
        cost_point hp hl hr hσ (x := x) (t := t) (a := fun i => a i x)
          (g := fun i => g i x) (fun i h => ha i h x) (fun i h => hz i h x)
    _ = (3 : ℝ)^(p-1) * ∑ i ∈ A, ∫ x, cost p hp R (a i x) (g i x) := by
      rw [integral_const_mul,integral_finsetSum A (fun i h => hi i (hA h))]
    _ ≤ (3 : ℝ)^(p-1) * ∑ i ∈ A, C * mass R ξ i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) hc
    _ ≤ (3 : ℝ)^(p-1) * (C * (3*D)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount hC) hc
    _ = _ := by
      rw [show (3 : ℝ)^p = 3^(p-1) * 3 from
        (Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0) (p-1)).symm.trans
          (by rw [sub_add_cancel]) |>.symm]
      ring

end Strauss.High.Grid
end
