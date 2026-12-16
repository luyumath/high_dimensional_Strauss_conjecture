module

public import Strauss.High.CompactMass
public import Strauss.High.Drop
public import Strauss.High.SingleCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The constants and the two sums that give the uniform contraction in Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Filter Topology
variable {n : ℕ} {L R p c C t r : ℝ} {s : Finset (Index n)}

def cOne (p c : ℝ) := min (lowerCoeff p * c / 2) (1/2)

def cTwo (p C : ℝ) := 3 * C * upperCoeff p

def gamma0 (p c C : ℝ) := min (1/2) (cOne p c / (4 * cTwo p C))

theorem rates (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) :
    0 < cOne p c ∧ cOne p c ≤ 1/2 ∧ 0 < gamma0 p c C ∧ gamma0 p c C < 1 ∧
    0 ≤ cTwo p C * gamma0 p c C ∧ cTwo p C * gamma0 p c C ≤ cOne p c / 4 ∧
    0 < cOne p c / 4 ∧ cOne p c / 4 < 1 :=
  have a : 0 < cOne p c := lt_min (half_pos (mul_pos (coeffs hp).1 hc)) (by norm_num)
  have b : cOne p c ≤ 1/2 := min_le_right _ _
  have d : 0 < cTwo p C :=
    mul_pos (mul_pos (by norm_num) hC) (zero_lt_one.trans_le (coeffs hp).2.1)
  ⟨a,b,constants a b d⟩

theorem sum_drop (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    {D d D' : ℝ} (hd : 0 ≤ d) {ξ a b : Index n → ℝ}
    (hA : ∑ i ∈ active s L t, mass R ξ i ≤ 3 * D)
    (hB : 1/2 * d ≤ ∑ i ∈ middle s L t, mass R ξ i)
    (hu : ∀ i ∈ active s L t, a i ≤ C * upperCoeff p * gamma0 p c C * mass R ξ i)
    (hl : ∀ i ∈ middle s L t, c * mass R ξ i ≤ b i)
    (hdp : D' ≤ D + (∑ i ∈ active s L t, a i) -
      lowerCoeff p * (∑ i ∈ middle s L t, b i)) :
    D' ≤ (1 + cTwo p C * gamma0 p c C) * D - cOne p c * d := by
  have h₁ := Finset.sum_le_sum hu
  have h₂ := Finset.sum_le_sum hl
  rw [← Finset.mul_sum] at h₁ h₂
  have hC' := zero_lt_one.trans_le (coeffs hp).2.1
  have hg := (rates hp hc hC).2.2.1
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hA
    (show 0 ≤ C * upperCoeff p * gamma0 p c C by positivity))
  have h₄ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hB hc.le).trans h₂)
    (coeffs hp).1.le
  have h₅ := mul_le_mul_of_nonneg_right
    (show cOne p c ≤ lowerCoeff p * c / 2 from min_le_left _ _) hd
  unfold cTwo
  linarith only [h₃,h₄,h₅,hdp]

theorem contraction {E E' : ℝ × Space n → ℝ} {F : Set (ℝ × Space n)}
    (hp : 1 < p) (hc : 0 < c) (hC : 0 < C)
    (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x))
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0))
    (hF : IsCompact F)
    (hmiss : ∀ t ≥ 0, Real.exp (-t) * missed E F t ≤ maxMass (total E) / 2)
    (hhalf : ∀ t ≥ 0, ∀ x, E (t,x) / 2 ≤ E' (t,x))
    (hdrop : ∀ t ≥ 0, total E' t ≤ (1 + cTwo p C * gamma0 p c C) * total E t -
      cOne p c * ∫ x in slice F t, E (t,x)) :
    BddAbove (weighted (total E') '' time) ∧
      maxMass (total E') ≤ (1 - cOne p c / 4) * maxMass (total E) := by
  obtain ⟨a,b,_,_,h₁,h₂,_⟩ := rates hp hc hC
  refine contract a b h₁ h₂ (mass_bdd (total_cont he hout) htail)
    (fun t ht => integral_nonneg (hn t ht)) ?_
  intro t ht
  have heq := slice_total (slice_integrable he hout ht) hF
  have hpos : 0 ≤ missed E F t := integral_nonneg (hn t ht)
  have hz : 0 ≤ total E' t := integral_nonneg fun x =>
    (div_nonneg (hn t ht x) (by norm_num)).trans (hhalf t ht x)
  refine ⟨∫ x in slice F t, E (t,x),integral_nonneg (hn t ht),?_,?_,hz,hdrop t ht⟩
  · exact (le_add_of_nonneg_right hpos).trans_eq heq
  · rw [← heq,add_sub_cancel_left]
    exact hmiss t ht

end Strauss.High.Grid
end
