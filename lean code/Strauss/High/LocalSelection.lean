module

public import Strauss.High.InnerBall
public import Strauss.High.IterationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One fixed inner ball works for all sufficiently late corrections. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {R : ℕ → ℝ} {D B : Set (Space n)}

theorem levelRegion_eventually (ht : 0 < t) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ x ∈ closure D, m ≤ E (t,x)) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ closure D, (t,x) ∈ levelRegion E j := by
  have ha : Tendsto (fun j : ℕ => 1 / ((j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (gt_mem_nhds ht), hb.eventually (eventually_ge_atTop t),
    ha.eventually (gt_mem_nhds hm)] with j hj hj' hj''
  exact fun x hx => ⟨⟨hj.le,hj'⟩,hj''.le.trans (hmin x hx)⟩

theorem radius_eventually (hr : ∀ j, R j ≤ iterationScale σ j)
    (hd : 0 < sInf (Set.image2 dist (closure D) Bᶜ)) :
    ∀ᶠ j : ℕ in atTop, 2 * Real.sqrt n * R j < sInf (Set.image2 dist (closure D) Bᶜ) := by
  have h : Tendsto (fun j => 2 * Real.sqrt n * iterationScale σ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (iterationScale_tendsto σ).const_mul (2 * Real.sqrt n)
  filter_upwards [h.eventually (gt_mem_nhds hd)] with j hj
  exact (mul_le_mul_of_nonneg_left (hr j) (by positivity : 0 ≤ 2 * Real.sqrt n)).trans_lt hj

theorem pos_ball_integral {f : Space n → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hn : ∀ x, 0 ≤ f x) {z : Space n} (hz : 0 < f z) {d : ℝ} (hd : 0 < d) :
    0 < ∫ x in ball z d, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi.integrableOn]
  exact (hf.isOpen_support.inter isOpen_ball).measure_pos volume ⟨z,hz.ne',mem_ball_self hd⟩

theorem select_inner (hn : 0 < n) (ht : 0 < t)
    (hc : Continuous (fun x => E (t,x))) (hi : Integrable (fun x => E (t,x)))
    (he : ∀ x, 0 ≤ E (t,x)) (hr : ∀ j, R j ≤ iterationScale σ j)
    {y : Space n} {ρ : ℝ} (hB : (ball y ρ ∩ {x | 0 < E (t,x)}).Nonempty) :
    ∃ (z : Space n) (d : ℝ), 0 < d ∧ closure (ball z d) ⊆ ball y ρ ∧
      (0 < ∫ x in ball z d, E (t,x)) ∧
      ∀ᶠ j : ℕ in atTop,
        (∀ x ∈ closure (ball z d), (t,x) ∈ levelRegion E j) ∧
        2 * Real.sqrt n * R j < sInf (Set.image2 dist (closure (ball z d)) (ball y ρ)ᶜ) := by
  obtain ⟨z,d,hd,hsub,hgap,v,_,hv,hm⟩ := exists_inner_ball hn hc hB
  have hz : 0 < E (t,z) := hv.trans_le (hm (subset_closure (mem_ball_self hd)))
  refine ⟨z,d,hd,hsub,pos_ball_integral hc hi he hz hd,?_⟩
  exact (levelRegion_eventually (E := E) (D := ball z d) ht hv
    (fun _ hx => hm hx)).and (radius_eventually hr hgap)

end Strauss.High.Grid
end
