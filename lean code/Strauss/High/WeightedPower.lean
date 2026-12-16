module

public import Strauss.High.WeightedInitialTime
public import Strauss.High.BasePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small and large times in the estimate for the weighted error. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem weighted_short_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hα : 0 < α) (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x)
    (hA : 0 ≤ R) (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |weightedBase a b V f p ε (t,x)| ≤ R*(1+t)^(-α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x : Space n,
      |forwardWave (jetAdjust (weightedDatum a b p f)) (t,x) - weight a b (t,x) * |weightedBase a b V f p ε (t,x)|^p| ≤ C*t := by
  obtain ⟨L,hL⟩ := weightedDatum_lipschitz ha hb hp f
  obtain ⟨D,hD,hd⟩ := jetAdjust_wave_error hL
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨B,hB,hv⟩ := weighted_initial_error ha hb hp hV hs hf
  have hp₀ : 0 < p := by linarith
  refine ⟨D+(b*M^p+p*(R+M)^(p-1)*B), by positivity, ?_⟩
  intro ε hε t ht x
  have h₁ : |weightedBase a b V f p ε (t,x)| ≤ R :=
    (hu ε hε t ht.1 x).trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right ht.1) (neg_nonpos.mpr hα.le)))
  have h₂ : |f x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
  have h₃ := small_power_error hp h₁ h₂ (hv ε hε t ht x)
  have hw : |weight a b (0,x) - weight a b (t,x)| ≤ b*t := by
    simpa only [dist_self, mul_zero, add_zero, dist_zero_left, Real.norm_eq_abs,
      abs_of_nonneg ht.1] using weight_diff ha hb (le_refl 0) ht.1 x x
  have hW := (isWeight_weight n ha hb).2 (t,x) ht.1
  rw [add_mul, add_mul, mul_right_comm b (M^p)]
  refine (abs_sub_le _ (weightedDatum a b p f x) _).trans (add_le_add (hd t ht x) ?_)
  refine (coefficient_diff hW (Real.rpow_nonneg (abs_nonneg (f x)) p)).trans ?_
  exact add_le_add (mul_le_mul hw (Real.rpow_le_rpow (abs_nonneg _) h₂ hp₀.le)
    (by positivity) (mul_nonneg hb ht.1)) (by rw [abs_sub_comm]; exact h₃)

theorem weighted_long_error (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hf : ∀ y, r < ‖y‖ → f y = 0) (hA : 0 ≤ R)
    (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |weightedBase a b V f p ε (t,x)| ≤ R*(1+t)^(-alpha p hp)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 1, ∀ x : Space n,
      |forwardWave (jetAdjust (weightedDatum a b p f)) (t,x) - weight a b (t,x) * |weightedBase a b V f p ε (t,x)|^p| ≤
        C*(1+t)^(-alpha p hp-2) := by
  obtain ⟨_,B,_,hB,h⟩ := weighted_adjustment_decay ha hb hp hf (alpha p hp)
  refine ⟨B+R^p, by positivity, ?_⟩
  intro ε hε t ht x
  have ht₀ := zero_le_one.trans ht
  rw [add_mul]
  refine (abs_sub_le _ 0 _).trans ?_
  have hw := (isWeight_weight n ha hb).2 (t,x) ht₀
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hw.1,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact add_le_add (h t ht₀ x).2
    ((mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) p) hw.2).trans
      (time_decay_power hp hA ht₀ (hu ε hε t ht₀ x)))

end Strauss.High.Grid
end
