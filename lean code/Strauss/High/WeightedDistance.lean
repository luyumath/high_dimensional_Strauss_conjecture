module

public import Strauss.High.WeightedFirstSum
public import Strauss.High.SeparateSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform L¹ distance to the starting supersolution and selection at time one. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ} {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {f g : SpatialTest n}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {s : WeightedCorrectionSequence p hp W r σ c C w₀}

theorem WeightedCorrectionSequence.ConvergesTo.uniform_first (hl : s.ConvergesTo u)
    (hs : u.Supported r) (T : ℝ) :
    TendstoUniformlyOn (fun j t => ∫ x, ‖s.value j (t,x) - u.inLp t x‖)
      (fun _ => 0) atTop (Icc 0 T) := by
  let K := closedBall (0 : Space n) (T+r)
  have hK : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let A := Reuse.LpToL1RestrictCLM (𝕜 := ℝ) (F := ℝ)
    (p := ENNReal.ofReal p) (μ := volume) K hK
  have hu := A.uniformContinuous.comp_tendstoUniformlyOn (hl.position T)
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with j hj
  intro t ht
  have he := restricted_distance hK (sliceLp p (s.value j) t) (u.inLp t)
    (s.value_ae ht.1 p j) (EventuallyEq.refl _ _)
    (zero_outside hs ht ((s.valid j).upper.cone t ht.1))
  rw [he,dist_zero_left,Real.norm_of_nonneg dist_nonneg,dist_comm]
  exact hj t ht

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))] in
theorem weighted_distance_via_slice (hs : u.Supported r) (ht : 0 ≤ t)
    (hw : IsWeightedSupersolution p r W w) (h₀ : IsWeightedSupersolution p r W w₀) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤ (∫ x, ‖w (t,x) - u.inLp t x‖) +
      ∫ x, ‖w (t,x) - w₀ (t,x)‖ := by
  have hu := integrable_slice hp hs ht
  have hi : Integrable (fun x => w (t,x)) volume :=
    (slice_cont hw.regular.continuousOn ht).integrable_of_hasCompactSupport
      (slice_support hw.cone ht)
  have hstart : Integrable (fun x => w₀ (t,x)) volume :=
    (slice_cont h₀.regular.continuousOn ht).integrable_of_hasCompactSupport
      (slice_support h₀.cone ht)
  refine (integral_mono (hu.sub hstart).norm
    ((hi.sub hu).norm.add (hi.sub hstart).norm) ?_).trans_eq
    (integral_add (hi.sub hu).norm (hi.sub hstart).norm)
  intro x
  change ‖u.inLp t x - w₀ (t,x)‖ ≤ ‖w (t,x) - u.inLp t x‖ + ‖w (t,x) - w₀ (t,x)‖
  rw [norm_sub_rev (w (t,x)) (u.inLp t x)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem WeightedCorrectionSequence.ConvergesTo.first_distance (hl : s.ConvergesTo u)
    (hs : u.Supported r)
    (hW : IsWeight W) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : t ∈ Icc 0 T) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤
      ((3:ℝ)^p * C * Real.exp T * maxMass (total (weightedExcess p W w₀))) / (cOne p c / 4) * σ^2 := by
  have he := ((hl.uniform_first hs T).tendsto_at ht).add_const
    (((3:ℝ)^p * C * Real.exp T * maxMass (total (weightedExcess p W w₀))) / (cOne p c / 4) * σ^2)
  rw [zero_add] at he
  exact ge_of_tendsto he (Eventually.of_forall fun j =>
    (weighted_distance_via_slice hs ht.1 (s.valid j).upper s.initial).trans
      (add_le_add le_rfl (s.first_partial hW hσ hC hθ hθ' ht j)))

theorem WeightedCorrectionSequence.ConvergesTo.distance_scale (hl : s.ConvergesTo u)
    (hs : u.Supported r)
    (hW : IsWeight W) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hM : maxMass (total (weightedExcess p W w₀)) ≤ D * ε^p) (ht : t ∈ Icc 0 T) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤
      ((3:ℝ)^p * C * Real.exp T * D / (cOne p c / 4)) * σ^2 * ε^p := by
  refine (hl.first_distance hs hW hσ hC hθ hθ' ht).trans ?_
  have hl' := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ (3:ℝ)^p * C * Real.exp T by positivity)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl' hθ.le)
    (sq_nonneg σ)).trans_eq (by ring)

theorem weighted_separate_slices (hW : IsWeight W) (hw : IsWeightedSupersolution p r W w₀)
    (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < weightedExcess p W w₀ (t,x))
    (v : Ioc (0 : ℝ) 1 → Weak.SolutionCurve n p (q p hp))
    (S : ∀ a : Ioc (0 : ℝ) 1, WeightedCorrectionSequence p hp W r (a : ℝ) c C w₀)
    (hl : ∀ a, (S a).ConvergesTo (v a))
    (hr : ∀ a, (v a).Regular) (hs : ∀ a, (v a).Supported r)
    (hex : ∀ a, ExactLp p (v a).value) :
    ∃ τ : ℕ → Ioc (0 : ℝ) 1, (τ 0 : ℝ) = 1 ∧
      ∀ i j, i ≠ j →
        0 < ‖(v (τ i)).inLp 1 - (v (τ j)).inLp 1‖ ∧
        ¬ (v (τ i)).value =ᵐ[spaceTimeMeasure n] (v (τ j)).value := by
  have hm := hw.mass_pos hp hW zero_le_one
    (hE 1 zero_lt_one 0 (by simp))
  have hA : 0 < ((3:ℝ)^p * C * Real.exp 1 * maxMass (total (weightedExcess p W w₀))) / (cOne p c / 4) := by positivity
  exact separate_at_one hp v (slice_cont hw.regular.continuousOn zero_le_one)
    (slice_support hw.cone zero_le_one) hA hr hs hex
    (fun a => (hl a).first_distance (hs a) hW a.property.1 hC hθ hθ'
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))

end Strauss.High.Grid
end
