module

public import Strauss.High.WeightedPower
public import Strauss.High.BaseComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with Ψ, uniformly over the range 0 < ε ≤ 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem weighted_base_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 11 ≤ n) (hp : pConf n (by omega) < p) (hr : 0 < r) (hrR : r < R)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    let α := alpha p (one_lt_of_pConf_lt hp)
    let k := jetAdjust (weightedDatum a b p f)
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |weightedBase a b V f p ε (t,x)| ≤ A*(1+t)^(-α) ∧
      |forwardWave k (t,x) - weight a b (t,x) * |weightedBase a b V f p ε (t,x)|^p| ≤ C*barrierPsi α R r (t,x) := by
  intro α k
  have hp₁ := one_lt_of_pConf_lt hp
  have hp₀ : 0 < p := by linarith
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp₁)
  have ham : α < m n := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp₁).mp hp
  have hfex : ∀ y, r < ‖y‖ → f y = 0 := by
    intro y hy
    rw [← hf]
    exact hs 0 le_rfl y (by simpa only [zero_add] using hy)
  obtain ⟨A,hA,hu⟩ := weightedBase_decay ha hb hn hp₁ ham hfex hdec
  let E := fun (ε : ℝ) (z : ℝ × Space n) => forwardWave k z - weight a b z * |weightedBase a b V f p ε z|^p
  have hout : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n, t+r < ‖x‖ → E ε (t,x) = 0 := by
    intro ε _ t ht x hx
    obtain ⟨hv,hk⟩ := weightedBase_outside a b hp₁ hfex hs ht hx ε
    dsimp only [E, k]
    rw [hv, hk, abs_zero, Real.zero_rpow hp₀.ne', mul_zero, sub_zero]
  obtain ⟨C,hC,h⟩ := comparison_to_barrier E hα hr hrR hout
    (weighted_short_error ha hb hp₁ hα hV hs hf hA hu)
    (weighted_long_error ha hb hp₁ hfex hA hu)
  exact ⟨A,C,hA,hC,fun ε hε t ht x => ⟨hu ε hε t ht x,h ε hε t ht x⟩⟩

end Strauss.High.Grid
end
