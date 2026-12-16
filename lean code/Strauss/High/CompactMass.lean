module

public import Strauss.High.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compact set capturing the weighted error simultaneously on every time slice. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Metric Filter Topology

variable {n : ℕ} {r : ℝ} {E : ℝ × Space n → ℝ} {F K : Set (ℝ × Space n)}

theorem nonempty_of_missed (hm : 0 < maxMass (total E))
    (hmiss : ∀ t ≥ 0, Real.exp (-t) * missed E F t ≤ maxMass (total E) / 2) :
    F.Nonempty := by
  by_contra h
  have hz := Set.not_nonempty_iff_eq_empty.mp h
  have hu : maxMass (total E) ≤ maxMass (total E) / 2 := by
    have hne : (weighted (total E) '' time).Nonempty :=
      ⟨_,0,(show 0 ∈ time from le_rfl),rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨t,ht,rfl⟩
    simpa only [hz,missed,slice,mem_empty_iff_false,Set.ofPred_false,
      compl_empty,setIntegral_univ,weighted,total] using hmiss t ht
  linarith only [hm,hu]

set_option maxHeartbeats 500000 in
/-- Adding K before selecting the cylinders can only decrease the missed mass. -/
theorem compact_mass (he : ContinuousOn E {y | 0 ≤ y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) (hzero : ∀ x, E (0,x) = 0)
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) (hm : 0 < maxMass (total E))
    (hK : IsCompact K) (hKp : K ⊆ positive E) :
    ∃ F : Set (ℝ × Space n), IsCompact F ∧ F.Nonempty ∧ K ⊆ F ∧ F ⊆ positive E ∧
      ∀ t ≥ 0, Real.exp (-t) * missed E F t ≤ maxMass (total E) / 2 := by
  have hz : total E 0 = 0 := by simp only [total,hzero,integral_zero]
  obtain ⟨a,b,ha,_,hwin⟩ := window (total_cont he hout) hz htail hm
  let B := closedBall (0 : Space n) (b+r)
  let C := Icc a b ×ˢ B
  have hb : IsCompact B := isCompact_closedBall _ _
  have hc : IsCompact C := isCompact_Icc.prod hb
  have hec : ContinuousOn E C := he.mono fun _ h => ha.le.trans h.1.1
  have hv : 0 < volume.real B + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let η := maxMass (total E) / 2 / (volume.real B + 1)
  have hη : 0 < η := div_pos (half_pos hm) hv
  have hsmall : η * volume.real B ≤ maxMass (total E) / 2 :=
    ((mul_lt_mul_of_pos_left (lt_add_one _) hη).trans_eq (div_mul_cancel₀ _ hv.ne')).le
  let A := C ∩ E ⁻¹' Ici η
  have hA : IsCompact A :=
    hc.of_isClosed_subset (hec.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici)
      inter_subset_left
  have hp : A ⊆ positive E := fun _ hy =>
    ⟨ha.trans_le hy.1.1.1, hη.trans_le hy.2⟩
  have hmass (t) (ht : 0 ≤ t) : Real.exp (-t) * missed E A t ≤ maxMass (total E) / 2 := by
    have hi := slice_integrable he hout ht
    by_cases hs : t ∈ Icc a b
    · have hbound : missed E A t ≤ η * volume.real B :=
        level_mass hb hA hi hη
          (fun x hx => hout t ht x (lt_of_not_ge fun h =>
            hx (mem_closedBall.mpr ((dist_zero_right x).trans_le (h.trans
              (add_le_add_left hs.2 r))))))
          (fun _ hx h => ⟨⟨hs,hx⟩,h⟩)
      exact (mul_le_mul_of_nonneg_left (hbound.trans hsmall) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (half_pos hm).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    · exact (mul_le_mul_of_nonneg_left (missed_le hi (hn t ht) A)
        (Real.exp_pos _).le).trans (hwin t ht hs)
  refine ⟨A ∪ K, hA.union hK, (nonempty_of_missed hm hmass).mono subset_union_left,
    subset_union_right, union_subset hp hKp,?_⟩
  intro t ht
  exact (mul_le_mul_of_nonneg_left (missed_mono (slice_integrable he hout ht) (hn t ht)
    subset_union_left) (Real.exp_pos _).le).trans (hmass t ht)

end Strauss.High.Grid
end
