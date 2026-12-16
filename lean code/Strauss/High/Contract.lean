module

public import Strauss.Space
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The residual supremum of Section 3.1 and the contraction estimate of Section 3.4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Filter Topology

variable {D D' : ℝ → ℝ}

/-- Weighted total mass. The half-line includes the initial time. -/
def weighted (D : ℝ → ℝ) (t : ℝ) := Real.exp (-t) * D t

def maxMass (D : ℝ → ℝ) := sSup (weighted D '' time)

theorem weighted_cont (hd : ContinuousOn D time) : ContinuousOn (weighted D) time :=
  (Real.continuous_exp.comp continuous_id.neg).continuousOn.mul hd

theorem mass_bdd (hd : ContinuousOn D time) (ht : Tendsto (weighted D) atTop (𝓝 0)) :
    BddAbove (weighted D '' time) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  have hc : ContinuousOn (weighted D) (Icc 0 T) :=
    (weighted_cont hd).mono fun _ h => h.1
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max A 1,?_⟩
  rintro _ ⟨t,h,rfl⟩
  exact (le_total t T).elim
    (fun l => (hA (mem_image_of_mem _ ⟨h,l⟩)).trans (le_max_left _ _))
    (fun l => (hT t l).le.trans (le_max_right _ _))

theorem weighted_le {t : ℝ} (hb : BddAbove (weighted D '' time)) (h : 0 ≤ t) :
    weighted D t ≤ maxMass D :=
  le_csSup hb (mem_image_of_mem _ (show t ∈ time from h))

theorem maxMass_nonneg (hb : BddAbove (weighted D '' time)) (hd : ∀ t ≥ 0, 0 ≤ D t) :
    0 ≤ maxMass D :=
  (mul_nonneg (Real.exp_pos _).le (hd 0 le_rfl)).trans (weighted_le hb le_rfl)

/-- The sign of 1+b-c is needed before replacing the first mass by its supremum. -/
theorem contracted_slice {c b t d : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ c/4)
    (hD : weighted D t ≤ maxMass D) (hm : 0 ≤ maxMass D)
    (hmiss : Real.exp (-t) * (D t - d) ≤ maxMass D / 2)
    (hdrop : D' t ≤ (1+b)*D t - c*d) :
    weighted D' t ≤ (1 - c/4) * maxMass D := by
  have hcoef : 0 ≤ 1+b-c := by linarith only [hb,hc']
  calc
    weighted D' t ≤ Real.exp (-t) * ((1+b)*D t - c*d) :=
      mul_le_mul_of_nonneg_left hdrop (Real.exp_pos _).le
    _ = (1+b-c) * weighted D t + c * (Real.exp (-t) * (D t - d)) := by unfold weighted; ring
    _ ≤ (1+b-c) * maxMass D + c * (maxMass D / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hD hcoef) (mul_le_mul_of_nonneg_left hmiss hc.le)
    _ = (1+b-c/2) * maxMass D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hb']) hm

/-- The pointwise upper bound also bounds the set defining the new supremum. -/
theorem contract {c b : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ c/4) (hbd : BddAbove (weighted D '' time))
    (hd : ∀ t ≥ 0, 0 ≤ D t)
    (hs : ∀ t ≥ 0, ∃ d, 0 ≤ d ∧ d ≤ D t ∧
      Real.exp (-t) * (D t - d) ≤ maxMass D / 2 ∧
      0 ≤ D' t ∧ D' t ≤ (1+b)*D t - c*d) :
    BddAbove (weighted D' '' time) ∧ maxMass D' ≤ (1 - c/4) * maxMass D :=
  have hu : (1 - c/4) * maxMass D ∈ upperBounds (weighted D' '' time) :=
    fun _ ⟨t,ht,e⟩ =>
      let ⟨_,_,_,miss,_,drop⟩ := hs t ht
      e ▸ contracted_slice hc hc' hb hb' (weighted_le hbd ht)
        (maxMass_nonneg hbd hd) miss drop
  ⟨⟨_, hu⟩, csSup_le ⟨_,0,(show 0 ∈ time from le_rfl),rfl⟩ hu⟩

theorem constants {c C : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hC : 0 < C) :
    let γ := min (1/2) (c / (4*C))
    0 < γ ∧ γ < 1 ∧ 0 ≤ C * γ ∧ C * γ ≤ c/4 ∧ 0 < c/4 ∧ c/4 < 1 := by
  intro γ
  have hg : 0 < γ := lt_min (by norm_num) (by positivity)
  have hu : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hm : γ * (4*C) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨hg,hu,(mul_pos hC hg).le,by linarith only [hm],by positivity,by linarith only [hc']⟩

end Strauss.High.Grid
end
