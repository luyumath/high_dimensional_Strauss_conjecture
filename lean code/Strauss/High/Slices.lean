module

public import Strauss.High.Residual
public import Strauss.High.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First restrict time, then truncate the residual from below, as in the proof of (compactmass). -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Metric Filter Topology

variable {n : ℕ} {r t : ℝ} {E : ℝ × Space n → ℝ} {F K : Set (ℝ × Space n)}

theorem window {D : ℝ → ℝ} (hd : ContinuousOn D time) (hzero : D 0 = 0)
    (htail : Tendsto (weighted D) atTop (𝓝 0)) (hm : 0 < maxMass D) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ≥ 0, t ∉ Icc a b → weighted D t ≤ maxMass D / 2 := by
  obtain ⟨d,hδ,hs⟩ := Metric.continuousOn_iff.mp (weighted_cont hd)
    0 (show 0 ∈ time from le_rfl) _ (half_pos hm)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (half_pos hm)))
  have hz : weighted D 0 = 0 := by simp only [weighted,hzero,mul_zero]
  refine ⟨d,max d T + 1,hδ,(le_max_left _ _).trans_lt (lt_add_one _),?_⟩
  intro t ht hout
  rcases lt_or_ge t d with h|h
  · have v := hs t ht (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht] using h)
    rw [hz,Real.dist_eq,sub_zero] at v
    exact (le_abs_self _).trans v.le
  · have big : max d T + 1 < t := lt_of_not_ge (fun h' => hout ⟨h,h'⟩)
    exact (hT t (by linarith only [big,le_max_right d T])).le

def slice (F : Set (ℝ × Space n)) (t : ℝ) := {x | (t,x) ∈ F}

theorem measurable_slice (hF : IsCompact F) (t : ℝ) : MeasurableSet (slice F t) :=
  (hF.isClosed.preimage (continuous_const.prodMk continuous_id :
    Continuous (fun x : Space n => (t,x)))).measurableSet

def missed (E : ℝ × Space n → ℝ) (F : Set (ℝ × Space n)) (t : ℝ) :=
  ∫ x in (slice F t)ᶜ, E (t,x)

theorem missed_mono (hf : Integrable (fun x => E (t,x))) (hn : ∀ x, 0 ≤ E (t,x))
    (h : F ⊆ K) : missed E K t ≤ missed E F t :=
  setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall (compl_subset_compl.mpr (show slice F t ⊆ slice K t
      from fun _ hx => h hx)))

theorem missed_le (hf : Integrable (fun x => E (t,x))) (hn : ∀ x, 0 ≤ E (t,x)) (F) :
    missed E F t ≤ total E t := by
  have h := missed_mono hf hn (show ∅ ⊆ F from empty_subset _)
  simpa only [missed, slice, mem_empty_iff_false, Set.ofPred_false, compl_empty,
    setIntegral_univ, total] using h

theorem slice_total (hf : Integrable (fun x => E (t,x))) (hF : IsCompact F) :
    (∫ x in slice F t, E (t,x)) + missed E F t = total E t :=
  integral_add_compl (measurable_slice hF t) hf

theorem level_mass {B : Set (Space n)} (hb : IsCompact B) (hF : IsCompact F)
    (hf : Integrable (fun x => E (t,x))) {η : ℝ} (hη : 0 < η)
    (hout : ∀ x ∉ B, E (t,x) = 0)
    (hlevel : ∀ x ∈ B, η ≤ E (t,x) → (t,x) ∈ F) :
    missed E F t ≤ η * volume.real B := by
  let f := fun x => E (t,x)
  let C := (slice F t)ᶜ
  have hm : MeasurableSet C := (measurable_slice hF t).compl
  have hmeas := hb.measurableSet
  have hi : IntegrableOn (fun _ => η) B volume := integrableOn_const hb.measure_lt_top.ne
  have hu (x : Space n) : C.indicator f x ≤ B.indicator (fun _ => η) x := by
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        exact le_of_lt (lt_of_not_ge (fun h' => hx (hlevel x h h')))
      · rw [indicator_of_notMem hx]
        exact hη.le
    · rw [indicator_of_notMem h]
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        exact (hout x h).le
      · rw [indicator_of_notMem hx]
  have h := integral_mono (hf.indicator hm) (hi.integrable_indicator hmeas) hu
  rw [integral_indicator hm, integral_indicator hmeas, setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

end Strauss.High.Grid
end
