module

public import Strauss.High.WeightedAdjustment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The corrected free wave with the weighted initial error. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

def weightedBase (a b : ℝ) (V : ℝ × Space n → ℝ) (f : SpatialTest n) (p ε : ℝ) (z : ℝ × Space n) : ℝ :=
  V z + ε^(p-1) * jetAdjust (weightedDatum a b p f) z

theorem weightedBase_outside (a b : ℝ) (hp : 1 < p) (hf : ∀ y, r < ‖y‖ → f y = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    (ht : 0 ≤ t) (hx : t+r < ‖x‖) (ε : ℝ) :
    weightedBase a b V f p ε (t,x) = 0 ∧ forwardWave (jetAdjust (weightedDatum a b p f)) (t,x) = 0 := by
  have h : ∀ y, r < ‖y‖ → weightedDatum a b p f y = 0 := weightedDatum_outside hp hf
  refine ⟨?_,jetAdjust_wave_outside h ht (.inr hx)⟩
  rw [weightedBase, hs t ht x hx, jetAdjust_outside h ht (.inr hx), mul_zero, add_zero]

theorem weighted_adjustment_decay (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hf : ∀ y, r < ‖y‖ → f y = 0) (α : ℝ) :
    let k := jetAdjust (weightedDatum a b p f)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ≥ 0, ∀ x : Space n,
      |k (t,x)| ≤ A*(1+t)^(-α) ∧ |forwardWave k (t,x)| ≤ B*(1+t)^(-α-2) := by
  have h : ∀ y, r < ‖y‖ → weightedDatum a b p f y = 0 := weightedDatum_outside hp hf
  obtain ⟨L,hL⟩ := weightedDatum_lipschitz ha hb hp f
  have hc := jetAdjust_c2 hL
  obtain ⟨A,hA,h₁⟩ := cone_compact_decay hc.continuousOn (b := r) (T := 2)
    (fun _ ht _ hx => jetAdjust_outside h ht (.inr hx))
    (fun _ ht _ => jetAdjust_outside h (by linarith) (.inl ht.le)) α
  obtain ⟨B,hB,h₂⟩ := cone_compact_decay (forwardWave_continuous hc) (b := r) (T := 2)
    (fun _ ht _ hx => jetAdjust_wave_outside h ht (.inr hx))
    (fun _ ht _ => jetAdjust_wave_outside h (by linarith) (.inl ht)) (α+2)
  exact ⟨A,B,hA,hB,fun t ht x => ⟨h₁ t ht x, by
    rw [show -α - 2 = -(α+2) by ring]
    exact h₂ t ht x⟩⟩

theorem weightedBase_decay (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 11 ≤ n) (hp : 1 < p) (hα : α < m n)
    (hf : ∀ y, r < ‖y‖ → f y = 0)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |weightedBase a b V f p ε (t,x)| ≤ C*(1+t)^(-α) := by
  obtain ⟨D,hD,h⟩ := free_decay_alpha hn hα hdec
  obtain ⟨A,_,hA,_,h₁⟩ := weighted_adjustment_decay ha hb hp hf α
  refine ⟨D+A,add_nonneg hD hA,?_⟩
  intro ε hε t ht x
  rw [weightedBase,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h t ht x) ?_)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hε.1.le hε.2
    (by linarith : 0 ≤ p-1))).trans (h₁ t ht x).1

end Strauss.High.Grid
end
