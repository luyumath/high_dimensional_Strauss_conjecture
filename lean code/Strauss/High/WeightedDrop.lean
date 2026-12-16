module

public import Strauss.High.WeightedPositivePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted lower power estimate and the resulting decrease in mass. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}

set_option maxHeartbeats 500000 in
theorem weighted_drop_at {W : ℝ} (hw : W ∈ Ioc (0:ℝ) 1) (hp : 1 < p) (hm : 0 ≤ M) {v e : ℝ} {x : Space n} {a b : Index n → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hz : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0 ∧ b i = 0)
    (hv : ∀ i ∈ s, t ∈ outer L i.1 → x ∈ cube R i.2 → |v| ≤ M) :
    e + (∑ i ∈ s, b i) - W * (|v + ∑ i ∈ s, a i|^p - |v|^p) ≤
      e + (∑ i ∈ active s L t, (b i + upperCoeff p * M^(p-1) * a i)) -
        lowerCoeff p * ∑ i ∈ middle s L t, W * a i ^ p := by
  have hsum : ∑ i ∈ active s L t, b i = ∑ i ∈ s, b i :=
    sum_active fun i hi h => (hz i hi fun h' => h h'.1).2
  have h := drop_at hp hm (e := e) ha hz hv
  rw [Finset.sum_add_distrib, hsum] at h
  have hW := mul_le_mul_of_nonneg_left h hw.1.le
  have hu : 0 ≤ ∑ i ∈ active s L t, upperCoeff p * M^(p-1) * a i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg
      (zero_le_one.trans (coeffs hp).2.1) (Real.rpow_nonneg hm _)) (ha i (Finset.mem_filter.mp hi).1)
  rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum (middle s L t)]
  linarith only [hW,mul_le_of_le_one_left hu hw.2]

set_option maxHeartbeats 600000 in
theorem weighted_drop_integral {W : Space n → ℝ} (hW : ∀ x, W x ∈ Ioc (0:ℝ) 1) (hp : 1 < p) (hm : 0 ≤ M) {v e e' : Space n → ℝ}
    {a b : Index n → Space n → ℝ}
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hz : ∀ i ∈ s, ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ b i x = 0)
    (hv : ∀ i ∈ s, t ∈ outer L i.1 → ∀ x ∈ cube R i.2, |v x| ≤ M)
    (he : Integrable e) (he' : Integrable e')
    (hid : ∀ x, e' x = e x + (∑ i ∈ s, b i x) -
      W x * (|v x + ∑ i ∈ s, a i x|^p - |v x|^p))
    (hi : ∀ i ∈ s, Integrable (fun x => W x * a i x ^ p))
    (hj : ∀ i ∈ s, Integrable (fun x => b i x + upperCoeff p * M^(p-1) * a i x)) :
    (∫ x, e' x) ≤ (∫ x, e x) +
      (∑ i ∈ active s L t, ∫ x, b i x + upperCoeff p * M^(p-1) * a i x) -
        lowerCoeff p * (∑ i ∈ middle s L t, ∫ x, W x * a i x ^ p) := by
  have subA : active s L t ⊆ s := Finset.filter_subset _ _
  have subB : middle s L t ⊆ s := Finset.filter_subset _ _
  have hA := integrable_finsetSum (active s L t) fun i h => hj i (subA h)
  have hB := integrable_finsetSum (middle s L t) fun i h => hi i (subB h)
  have h := integral_mono he' ((he.add hA).sub (hB.const_mul (lowerCoeff p)))
    (fun x => (hid x).trans_le (weighted_drop_at (hW x) hp hm (s := s) (t := t) (R := R)
      (a := fun i => a i x) (b := fun i => b i x) (x := x)
      (fun i h => ha i h x) (fun i h => hz i h x) (fun i h ht => hv i h ht x)))
  rw [integral_sub' (he.add hA) (hB.const_mul (lowerCoeff p)),integral_add' he hA,
    integral_const_mul,integral_finsetSum _ (fun i h => hj i (subA h)),
    integral_finsetSum _ (fun i h => hi i (subB h))] at h
  exact h

end Strauss.High.Grid
end
