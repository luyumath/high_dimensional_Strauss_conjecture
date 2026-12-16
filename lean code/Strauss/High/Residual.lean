module

public import Strauss.High.Contract
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the residual mass and its zero case on the full half-line, Section 3.1. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {r t : ℝ} {E : ℝ × Space n → ℝ}

open Metric Filter Topology

def total (E : ℝ × Space n → ℝ) (t : ℝ) := ∫ x, E (t,x)

theorem slice_cont (he : ContinuousOn E {y | 0 ≤ y.1}) (ht : 0 ≤ t) :
    Continuous (fun x => E (t,x)) :=
  he.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

theorem slice_support (hout : ∀ s ≥ 0, ∀ x, s + r < ‖x‖ → E (s,x) = 0) (ht : 0 ≤ t) :
    HasCompactSupport (fun x => E (t,x)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (t+r)) fun x hx =>
    mem_closedBall.mpr ((dist_zero_right x).trans_le
      (le_of_not_gt fun h => hx (hout t ht x h)))

theorem slice_integrable (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ s ≥ 0, ∀ x, s + r < ‖x‖ → E (s,x) = 0) (ht : 0 ≤ t) :
    Integrable (fun x => E (t,x)) :=
  (slice_cont he ht).integrable_of_hasCompactSupport (slice_support hout ht)

theorem total_diff (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ s ≥ 0, ∀ x, s + r < ‖x‖ → E (s,x) = 0) {s T C : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hosc : ∀ x ∈ closedBall (0 : Space n) (T+r), dist (E (s,x)) (E (t,x)) ≤ C) :
    dist (total E s) (total E t) ≤ C * volume.real (closedBall (0 : Space n) (T+r)) := by
  let B := closedBall (0 : Space n) (T+r)
  have hzero : ∀ x ∉ B, E (s,x) - E (t,x) = 0 := by
    intro x hx
    have h : T+r < ‖x‖ := lt_of_not_ge fun h =>
      hx (mem_closedBall.mpr ((dist_zero_right x).trans_le h))
    rw [hout s hs.1 x (by linarith only [hs.2,h]), hout t ht.1 x (by linarith only [ht.2,h]),
        sub_zero]
  unfold total
  rw [dist_eq_norm, ← integral_sub (slice_integrable he hout hs.1)
      (slice_integrable he hout ht.1),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x => E (s,x) - E (t,x)) hzero]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun x hx => (dist_eq_norm _ _).symm.trans_le (hosc x hx))

theorem total_cont (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ s ≥ 0, ∀ x, s + r < ‖x‖ → E (s,x) = 0) :
    ContinuousOn (total E) time := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have ht₀ : 0 ≤ t := ht
  let T := t + 1
  let B := closedBall (0 : Space n) (T+r)
  let K := Icc 0 T ×ˢ B
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn E K := he.mono fun _ h => h.1.1
  have hv : 0 < volume.real B + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let a := ε / (volume.real B + 1)
  have ha : 0 < a := div_pos hε hv
  obtain ⟨δ,hδ,hun⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) a ha
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,?_⟩
  intro s hs hst
  have hd := lt_min_iff.mp hst
  have hsT : s ∈ Icc 0 T :=
    ⟨hs,by unfold T; linarith only [(abs_lt.mp ((Real.dist_eq s t) ▸ hd.1)).2]⟩
  have htT : t ∈ Icc 0 T := ⟨ht₀, le_add_of_nonneg_right zero_le_one⟩
  have hu (x) (hx : x ∈ B) : dist (E (s,x)) (E (t,x)) ≤ a :=
    (hun (s,x) ⟨hsT,hx⟩ (t,x) ⟨htT,hx⟩
      (by rw [Prod.dist_eq,dist_self]; exact max_lt hd.2 hδ)).le
  have hlt : a * volume.real B < ε :=
    (mul_lt_mul_of_pos_left (lt_add_one _) ha).trans_eq (div_mul_cancel₀ _ hv.ne')
  exact (total_diff he hout hsT htT hu).trans_lt hlt

theorem maxMass_zero_iff (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ s ≥ 0, ∀ x, s + r < ‖x‖ → E (s,x) = 0)
    (hn : ∀ s ≥ 0, ∀ x, 0 ≤ E (s,x))
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) :
    maxMass (total E) = 0 ↔ ∀ s ≥ 0, ∀ x, E (s,x) = 0 := by
  have hb := mass_bdd (total_cont he hout) htail
  constructor
  · intro hz s hs x
    by_contra h
    have hp : 0 < total E s := (slice_cont he hs).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (slice_support hout hs) (hn s hs) (x := x) h
    exact ((mul_pos (Real.exp_pos _) hp).trans_le (weighted_le hb hs)).ne' hz
  · intro h
    have z : ∀ s ≥ 0, weighted (total E) s = 0 := fun s hs => by
      simp only [weighted, total, h s hs, integral_zero, mul_zero]
    apply le_antisymm
    · exact csSup_le ⟨_,0,(show 0 ∈ time from le_rfl),rfl⟩
        (fun _ ⟨s,hs,e⟩ => e ▸ (z s hs).le)
    · exact (z 0 le_rfl).symm.trans_le (weighted_le hb le_rfl)

end Strauss.High.Grid
end
