module

public import Strauss.High.BaseDecay
public import Strauss.High.PowerDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two estimates for the difference between the wave operator on k and the power of the corrected wave. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem small_power_error (hp : 1 < p) {A B C s u v : ℝ}
    (hA : |u| ≤ A) (hB : |v| ≤ B) (hC : |u-v| ≤ C*s) :
    |(|u|^p) - (|v|^p)| ≤ (p*(A+B)^(p-1)*C)*s := by
  have hp₀ : 0 ≤ p := by linarith
  have hAB : |u|+|v| ≤ A+B := add_le_add hA hB
  have hpow := Real.rpow_le_rpow (by positivity) hAB (sub_nonneg.mpr hp.le)
  rw [mul_assoc _ C]
  exact (Reuse.abs_rpow_sub_abs_rpow_le hp.le u v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow hp₀) hC (abs_nonneg _)
      (mul_nonneg hp₀ ((by positivity : 0 ≤ (|u|+|v|)^(p-1)).trans hpow)))

theorem base_short_error (hp : 1 < p) (ha : 0 < a) (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x)
    (hA : 0 ≤ R) (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |baseWave V f p ε (t,x)| ≤ R*(1+t)^(-a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x : Space n,
      |forwardWave (jetAdjust (fun y => |f y|^p)) (t,x) - |baseWave V f p ε (t,x)|^p| ≤ C*t := by
  obtain ⟨L,hL⟩ := datum_power_lipschitz hp f
  obtain ⟨D,hD,hd⟩ := jetAdjust_wave_error hL
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨B,hB,hb⟩ := perturbed_initial_error hp hV hs hf
  have hp₀ : 0 < p := by linarith
  refine ⟨D+p*(R+M)^(p-1)*B, by positivity, ?_⟩
  intro ε hε t ht x
  have h₁ : |baseWave V f p ε (t,x)| ≤ R :=
    (hu ε hε t ht.1 x).trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right ht.1) (neg_nonpos.mpr ha.le)))
  have h₂ : |f x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
  have h₃ := small_power_error hp h₁ h₂ (hb ε hε t ht x)
  rw [add_mul]
  exact (abs_sub_le _ (|f x|^p) _).trans
    (add_le_add (hd t ht x) (by rw [abs_sub_comm]; exact h₃))

theorem time_decay_power (hp : 1 < p) {A u : ℝ} (hA : 0 ≤ A)
    (ht : 0 ≤ t) (h : |u| ≤ A*(1+t)^(-alpha p hp)) :
    |u|^p ≤ A^p * (1+t)^(-alpha p hp - 2) := by
  have ht₁ : 0 < 1+t := by positivity
  refine (Real.rpow_le_rpow (abs_nonneg _) h (by linarith : 0 ≤ p)).trans_eq ?_
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul ht₁.le, neg_mul, alpha_mul_p hp]
  rw [show -(alpha p hp+2) = -alpha p hp - 2 by ring]

theorem base_long_error (hp : 1 < p) (hf : ∀ y, b < ‖y‖ → f y = 0) (hA : 0 ≤ R)
    (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |baseWave V f p ε (t,x)| ≤ R*(1+t)^(-alpha p hp)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 1, ∀ x : Space n,
      |forwardWave (jetAdjust (fun y => |f y|^p)) (t,x) - |baseWave V f p ε (t,x)|^p| ≤
        C*(1+t)^(-alpha p hp-2) := by
  obtain ⟨_,B,_,hB,h⟩ := adjustment_decay hp hf (alpha p hp)
  refine ⟨B+R^p, by positivity, ?_⟩
  intro ε hε t ht x
  have ht₀ := zero_le_one.trans ht
  rw [add_mul]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact add_le_add (h t ht₀ x).2 (time_decay_power hp hA ht₀ (hu ε hε t ht₀ x))

end Strauss.High.Grid
end
