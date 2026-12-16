module

public import Strauss.High.WeightDifference
public import Strauss.High.InitialAdjustment
public import PDE.Analysis.Calculus.SignedPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Lipschitz estimate for the source at t = 0 in Section 6. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

def weightedDatum (a b p : ℝ) (f : SpatialTest n) (x : Space n) : ℝ :=
  weight a b (0,x) * |f x|^p

theorem coefficient_diff {c d u v : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (hu : 0 ≤ u) :
    |c*u - d*v| ≤ |c-d| * u + |u-v| := by
  rw [show c*u - d*v = (c-d)*u + d*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_pos hd.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hd.2)

theorem weightedDatum_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    {M D : ℝ} (hf : ∀ x, |f x| ≤ M) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ D) (x y : Space n) :
    |weightedDatum a b p f x - weightedDatum a b p f y| ≤
      (a/2*M^p + p*M^(p-1)*D)*dist x y := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  have hM := (abs_nonneg _).trans (hf x)
  have hw : |weight a b (0,x) - weight a b (0,y)| ≤ a/2 * dist x y := by
    simpa only [dist_self, mul_zero, zero_add] using
      weight_diff ha hb (le_refl 0) (le_refl 0) x y
  have hxy : |f x - f y| ≤ D * dist x y := by
    rw [dist_eq_norm]
    exact (convex_univ (𝕜 := ℝ) (E := Space n)).norm_image_sub_le_of_norm_fderiv_le
      (f := f) (fun z _ => f.contDiff.differentiable (by simp) z) (fun z _ => hD z)
        (mem_univ y) (mem_univ x)
  have hpow := Real.norm_rpow_sub_le_on_Icc hp.le
    (show |f x| ∈ Icc (0:ℝ) M from ⟨abs_nonneg _,hf x⟩)
    (show |f y| ∈ Icc (0:ℝ) M from ⟨abs_nonneg _,hf y⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hpow
  refine (coefficient_diff ((isWeight_weight n ha hb).2 (0,y) le_rfl)
    (Real.rpow_nonneg (abs_nonneg (f x)) p)).trans ?_
  rw [add_mul, mul_right_comm (a/2), mul_assoc _ D]
  exact add_le_add (mul_le_mul hw (Real.rpow_le_rpow (abs_nonneg _) (hf x) hp₀)
    (by positivity) (by positivity)) (hpow.trans (mul_le_mul_of_nonneg_left
      ((abs_abs_sub_abs_le_abs_sub _ _).trans hxy) (by positivity)))

open scoped NNReal

theorem weightedDatum_lipschitz (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    (f : SpatialTest n) : ∃ L : ℝ≥0, LipschitzWith L (weightedDatum a b p f) := by
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  obtain ⟨D,hD⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (f.contDiff.continuous_fderiv (by simp))
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  refine ⟨⟨a/2*M^p + p*M^(p-1)*D, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  rw [Real.dist_eq]
  exact weightedDatum_diff ha hb hp (f := f)
    (fun z => by simpa only [Real.norm_eq_abs] using hM z) hD x y

end Strauss.High.Grid
end
