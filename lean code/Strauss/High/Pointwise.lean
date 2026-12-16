module

public import Strauss.High.Count
public import Strauss.High.Powers
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The pointwise estimates for a finite sum of corrections, Section 3.4, parts (3) and (4). -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {ι : Type*} {I : Finset ι} {p M : ℝ}

/-- The coefficient in the one-cylinder lower bound. -/
def patchCoeff (p : ℝ) := ((3 : ℝ)^(p-1)+1) * upperCoeff p

theorem sum_three (hp : 1 ≤ p) (hI : I.card ≤ 3) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) :
    (∑ i ∈ I, a i) ^ p ≤ (3 : ℝ)^(p-1) * ∑ i ∈ I, a i ^ p :=
  have h : (I.card : ℝ) ≤ 3 := by exact_mod_cast hI
  (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg I hp ha).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr hp))
      (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (ha i hi) _)))

theorem norm_three {V : Type*} [SeminormedAddCommGroup V] (hp : 1 ≤ p)
    (hI : I.card ≤ 3) (g : ι → V) :
    ‖∑ i ∈ I, g i‖ ^ p ≤ (3 : ℝ)^(p-1) * ∑ i ∈ I, ‖g i‖ ^ p :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le I g) (zero_le_one.trans hp)).trans
    (sum_three hp hI (fun i _ => norm_nonneg (g i)))

theorem power_cost (hp : 1 < p) (hm : 0 ≤ M) (hI : I.card ≤ 3)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) :
    upperCoeff p * ((∑ i ∈ I, a i)^p + M^(p-1)*(∑ i ∈ I, a i)) ≤
      patchCoeff p * (∑ i ∈ I, (a i ^ p + M^(p-1)*a i)) := by
  have hC : 0 ≤ upperCoeff p := zero_le_one.trans (coeffs hp).2.1
  have hsum := Finset.sum_nonneg ha
  have hsum' : 0 ≤ ∑ i ∈ I, a i ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have h₁ := mul_le_mul_of_nonneg_left (sum_three hp.le hI ha) hC
  have h₂ := mul_nonneg hC hsum'
  have h₃ : 0 ≤ (3 : ℝ)^(p-1) * upperCoeff p * (M^(p-1) * ∑ i ∈ I, a i) :=
    mul_nonneg (mul_nonneg (by positivity) hC) (mul_nonneg (Real.rpow_nonneg hm _) hsum)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,patchCoeff]
  linarith only [h₁,h₂,h₃]

theorem penalty {e : ℝ} (he : 0 ≤ e) (hI : I.card ≤ 3) {ξ : ι → ℝ}
    (hξ : ∀ i ∈ I, ξ i ≤ e) : (∑ i ∈ I, ξ i / 6) ≤ e / 2 :=
  have h : (I.card : ℝ) ≤ 3 := by exact_mod_cast hI
  calc
    _ ≤ ∑ _ ∈ I, e/6 := Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right (hξ i hi)
      (by norm_num)
    _ = (I.card : ℝ) * (e/6) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 3 * (e/6) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = e/2 := by ring

theorem half_active (hp : 1 < p) (hm : 0 ≤ M) {v e : ℝ} (he : 0 ≤ e) (hv : |v| ≤ M)
    (hI : I.card ≤ 3) {a b ξ : ι → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i) (hξ : ∀ i ∈ I, ξ i ≤ e)
    (hbox : ∀ i ∈ I, patchCoeff p * (a i ^ p + M^(p-1)*a i) - ξ i/6 ≤ b i) :
    e/2 ≤ e + (∑ i ∈ I, b i) - (|v + ∑ i ∈ I, a i|^p - |v|^p) := by
  have hs := Finset.sum_le_sum hbox
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have ht := (two_powers hp hm hv (Finset.sum_nonneg ha)).2
  linarith only [hs, ht, power_cost hp hm hI ha, penalty he hI hξ]

open scoped Classical

variable {n : ℕ} {L R t : ℝ} {s : Finset (Index n)} {x : Space n}

def live (s : Finset (Index n)) (L R t : ℝ) (x : Space n) :=
  s.filter (fun i => t ∈ outer L i.1 ∧ x ∈ cube R i.2)

theorem sum_live {V : Type*} [AddCommMonoid V] {a : Index n → V}
    (hs : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0) :
    ∑ i ∈ live s L R t x, a i = ∑ i ∈ s, a i :=
  Finset.sum_subset (Finset.filter_subset _ _) fun i hi h =>
    hs i hi fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩)

theorem half_residual (hp : 1 < p) (hm : 0 ≤ M) (hl : 0 < L) (hr : 0 < R)
    {v e : ℝ} (he : 0 ≤ e) {a b ξ : Index n → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hzero : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0 ∧ b i = 0)
    (hbox : ∀ i ∈ s, t ∈ outer L i.1 → x ∈ cube R i.2 → |v| ≤ M ∧ ξ i ≤ e ∧
      patchCoeff p * (a i ^ p + M^(p-1)*a i) - ξ i/6 ≤ b i) :
    e/2 ≤ e + (∑ i ∈ s, b i) - (|v + ∑ i ∈ s, a i|^p - |v|^p) := by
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
    exact half_active hp hm he (hall j hj).1 (overlap hl hr s t x)
      (ξ := ξ) (fun i hi => ha i (Finset.mem_filter.mp hi).1)
      (fun i hi => (hall i hi).2.1) (fun i hi => (hall i hi).2.2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,Finset.sum_empty,add_zero,
        add_zero,sub_self,sub_zero]
    linarith only [he]

theorem pointwise_cost {V : Type*} [SeminormedAddCommGroup V]
    (hp : 1 ≤ p) (hl : 0 < L) (hr : 0 < R) {g : Index n → V}
    (hz : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → g i = 0) :
    ‖∑ i ∈ s, g i‖^p ≤ (3 : ℝ)^(p-1) * ∑ i ∈ active s L t, ‖g i‖^p := by
  have sub : live s L R t x ⊆ active s L t := fun i hi =>
    let h := Finset.mem_filter.mp hi
    Finset.mem_filter.mpr ⟨h.1,h.2.1⟩
  rw [← sum_live hz]
  exact (norm_three hp (overlap hl hr s t x) g).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      (by positivity))

end Strauss.High.Grid
end
