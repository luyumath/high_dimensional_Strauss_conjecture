module

public import Strauss.High.ConeStrip
public import Strauss.High.InitialAdjustment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time integral of the free wave and the first-order comparison with the datum. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem initial_time_integral (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (ht : 0 ≤ t) (x : Space n) :
    (∫ s in (0:ℝ)..t, forwardD (1,0) V (s,x)) = V (t,x) - V (0,x) := by
  have hc : ContinuousOn (fun s => V (s,x)) (Icc 0 t) :=
    hV.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => hs.1)
  have hd : ContinuousOn (fun s => forwardD (1,0) V (s,x)) (Icc 0 t) :=
    (forwardD_continuous hV _).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs => hs.1)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc ?_
    (hd.intervalIntegrable_of_Icc ht)
  intro s hs
  exact (time_hasDerivWithin hV hs.1.le x).mono
    (fun _ hy => hs.1.le.trans (le_of_lt hy))

theorem free_initial_error (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |V (t,x) - f x| ≤ C*t := by
  obtain ⟨C,hC,h⟩ := cone_derivative_bound hV hs 1 (1,0)
  refine ⟨C,hC,?_⟩
  intro t ht x
  rw [← hf x, ← initial_time_integral hV ht.1, ← Real.norm_eq_abs]
  have he : ∀ s ∈ uIoc 0 t, ‖forwardD (1,0) V (s,x)‖ ≤ C := by
    intro s hs'
    rw [uIoc_of_le ht.1] at hs'
    rw [Real.norm_eq_abs]
    exact h s ⟨hs'.1.le,hs'.2.trans ht.2⟩ x
  simpa only [sub_zero, abs_of_nonneg ht.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => forwardD (1,0) V (s,x)) he

theorem small_adjustment (hp : 1 < p) (f : SpatialTest n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |ε^(p-1) * jetAdjust (fun y => |f y|^p) (t,x)| ≤ C*t^2 := by
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb : ∀ y, |(|f y|^p)| ≤ M^p := by
    intro y
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hM y)
      (by linarith)
  refine ⟨M^p/2, by positivity, ?_⟩
  intro ε hε t ht x
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hε.1.le hε.2 (by linarith : 0 ≤ p-1))).trans
    ((jetAdjust_small hb ht.2 x).trans_eq (by ring))

theorem perturbed_initial_error (hp : 1 < p) (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      |(V (t,x) + ε^(p-1) * jetAdjust (fun y => |f y|^p) (t,x)) - f x| ≤ C*t := by
  obtain ⟨A,hA,h₁⟩ := free_initial_error hV hs hf
  obtain ⟨B,hB,h₂⟩ := small_adjustment hp f
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro ε hε t ht x
  rw [add_sub_right_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h₁ t ht x) ((h₂ ε hε t ht x).trans ?_))
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.1 ht.2) hB

end Strauss.High.Grid
end
