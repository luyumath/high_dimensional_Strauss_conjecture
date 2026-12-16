module

public import Strauss.High.WeightedPositivePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise lower bound for the weighted excess after summing the patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}

theorem weighted_half_active (hp : 1 < p) {W : ℝ} (hW : 0 ≤ W) (hm : 0 ≤ M) {v e : ℝ} (he : 0 ≤ e) (hv : |v| ≤ M)
    (hI : I.card ≤ 3) {a b ξ : ι → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hξ : ∀ i ∈ I, ξ i ≤ e)
    (hbox : ∀ i ∈ I, patchCoeff p * W * (a i ^ p + M^(p-1)*a i) - ξ i/6 ≤ b i) :
    e/2 ≤ e + (∑ i ∈ I, b i) - W * (|v + ∑ i ∈ I, a i|^p - |v|^p) := by
  have hs := Finset.sum_le_sum hbox
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have ht := (two_powers hp hm hv (Finset.sum_nonneg ha)).2
  have hcost := mul_le_mul_of_nonneg_left (ht.trans (power_cost hp hm hI ha)) hW
  linarith only [hs,hcost,penalty he hI hξ]

theorem weighted_half_residual (hp : 1 < p) {W : ℝ} (hW : 0 ≤ W) (hm : 0 ≤ M) (hl : 0 < L) (hr : 0 < R)
    {v e : ℝ} (he : 0 ≤ e) {a b ξ : Index n → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hzero : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0 ∧ b i = 0)
    (hbox : ∀ i ∈ s, t ∈ outer L i.1 → x ∈ cube R i.2 → |v| ≤ M ∧ ξ i ≤ e ∧
      patchCoeff p * W * (a i ^ p + M^(p-1)*a i) - ξ i/6 ≤ b i) :
    e/2 ≤ e + (∑ i ∈ s, b i) - W * (|v + ∑ i ∈ s, a i|^p - |v|^p) := by
  have ha' : ∑ i ∈ live s L R t x, a i = ∑ i ∈ s, a i :=
    sum_live fun i hi h => (hzero i hi h).1
  have hb' : ∑ i ∈ live s L R t x, b i = ∑ i ∈ s, b i :=
    sum_live fun i hi h => (hzero i hi h).2
  rw [← ha',← hb']
  by_cases h : (live s L R t x).Nonempty
  · obtain ⟨j,hj⟩ := h
    have hall (i) (hi : i ∈ live s L R t x) :=
      let h' := Finset.mem_filter.mp hi
      hbox i h'.1 h'.2.1 h'.2.2
    exact weighted_half_active hp hW hm he (hall j hj).1 (overlap hl hr s t x)
      (ξ := ξ) (fun i hi => ha i (Finset.mem_filter.mp hi).1)
      (fun i hi => (hall i hi).2.1) (fun i hi => (hall i hi).2.2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,Finset.sum_empty,add_zero,
        add_zero,sub_self,mul_zero,sub_zero]
    linarith only [he]

end Strauss.High.Grid
end
