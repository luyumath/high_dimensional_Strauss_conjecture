module

public import Strauss.High.Increment
public import Strauss.High.LocalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passage from the scalar lower bound to the integral drop in Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open scoped Classical

variable {n : ℕ} {p M L R t : ℝ} {s : Finset (Index n)}

/-- The bound on v is used only on the active cylinders. -/
theorem drop_at (hp : 1 < p) (hm : 0 ≤ M) {v e : ℝ} {x : Space n} {a b : Index n → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hz : ∀ i ∈ s, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i = 0 ∧ b i = 0)
    (hv : ∀ i ∈ s, t ∈ outer L i.1 → x ∈ cube R i.2 → |v| ≤ M) :
    e + (∑ i ∈ s, b i) - (|v + ∑ i ∈ s, a i|^p - |v|^p) ≤
      e + (∑ i ∈ active s L t, (b i + upperCoeff p * M^(p-1) * a i)) -
        lowerCoeff p * ∑ i ∈ middle s L t, a i ^ p := by
  have cost : lowerCoeff p * (∑ i ∈ s, a i)^p -
      upperCoeff p * M^(p-1) * (∑ i ∈ s, a i) ≤ |v + ∑ i ∈ s, a i|^p - |v|^p := by
    by_cases h : |v| ≤ M
    · exact (two_powers hp hm h (Finset.sum_nonneg ha)).1
    · have z : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero fun i hi =>
        (hz i hi (fun h' => h (hv i hi h'.1 h'.2))).1
      simp only [z, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero,
        add_zero,sub_self,le_refl]
  have hsum : ∑ i ∈ active s L t, (b i + upperCoeff p * M^(p-1) * a i) =
      ∑ i ∈ s, (b i + upperCoeff p * M^(p-1) * a i) := by
    apply sum_active
    intro i hi ht
    have h := hz i hi fun hx => ht hx.1
    rw [h.1,h.2,mul_zero,add_zero]
  have hsub : middle s L t ⊆ s := Finset.filter_subset _ _
  have low := mul_le_mul_of_nonneg_left (subfamily_power hsub a hp ha) (coeffs hp).1.le
  rw [hsum, Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [low,cost]

set_option maxHeartbeats 550000 in
/-- b is the wave operator applied to each correction. Its Laplacian is
removed only after integration. -/
theorem drop_integral (hp : 1 < p) (hm : 0 ≤ M) {v e e' : Space n → ℝ}
    {a b : Index n → Space n → ℝ}
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hz : ∀ i ∈ s, ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ b i x = 0)
    (hv : ∀ i ∈ s, t ∈ outer L i.1 → ∀ x ∈ cube R i.2, |v x| ≤ M)
    (he : Integrable e) (he' : Integrable e')
    (hid : ∀ x, e' x = e x + (∑ i ∈ s, b i x) -
      (|v x + ∑ i ∈ s, a i x|^p - |v x|^p))
    (hi : ∀ i ∈ s, Integrable (fun x => a i x ^ p))
    (hj : ∀ i ∈ s, Integrable (fun x => b i x + upperCoeff p * M^(p-1) * a i x)) :
    (∫ x, e' x) ≤ (∫ x, e x) +
      (∑ i ∈ active s L t, ∫ x, b i x + upperCoeff p * M^(p-1) * a i x) -
        lowerCoeff p * (∑ i ∈ middle s L t, ∫ x, a i x ^ p) := by
  have subA : active s L t ⊆ s := Finset.filter_subset _ _
  have subB : middle s L t ⊆ s := Finset.filter_subset _ _
  have hA := integrable_finsetSum (active s L t) fun i h => hj i (subA h)
  have hB := integrable_finsetSum (middle s L t) fun i h => hi i (subB h)
  have h := integral_mono he' ((he.add hA).sub (hB.const_mul (lowerCoeff p)))
    (fun x => (hid x).trans_le (drop_at hp hm (s := s) (t := t) (R := R)
      (a := fun i => a i x) (b := fun i => b i x) (x := x)
      (fun i h => ha i h x) (fun i h => hz i h x) (fun i h ht => hv i h ht x)))
  rw [integral_sub' (he.add hA) (hB.const_mul (lowerCoeff p)),integral_add' he hA,
    integral_const_mul,integral_finsetSum _ (fun i h => hj i (subA h)),
    integral_finsetSum _ (fun i h => hi i (subB h))] at h
  exact h

end Strauss.High.Grid
end
