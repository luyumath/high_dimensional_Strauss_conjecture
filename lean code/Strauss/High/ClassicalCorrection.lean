module

public import Strauss.High.Supersolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One simultaneous correction of the actual C² supersolution. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

/-- The reduction proposition with the local lower bound. The constants precede
the supersolution, the mesh bound and the compact set. The same witness supplies
both the global contraction and the bounds on every admissible pair of balls. -/
theorem classical_correction (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (r : ℝ) (w : ℝ × Space n → ℝ), IsSupersolution p r w →
    ∀ (σ : ℝ) (K : Set (ℝ × Space n)), 0 < σ → IsCompact K → K ⊆ positive (excess p w) →
    ∃ (R : ℝ) (h : SpacetimeTest n),
      Reduction p (one_lt_of_pConf_lt hp) σ c C (excess p w) w K R h ∧
      IsSupersolution p r (w+⇑h) ∧
      (∀ x, (w+⇑h) (0,x) = w (0,x) ∧
        derivWithin (fun s => (w+⇑h) (s,x)) time 0 = derivWithin (fun s => w (s,x)) time 0) ∧
      (∀ t ≥ 0, ∀ x, excess p w (t,x)/2 ≤ excess p (w+⇑h) (t,x)) ∧
      maxMass (total (excess p (w+⇑h))) ≤ (1-cOne p c/4)*maxMass (total (excess p w)) := by
  obtain ⟨c,C,hc,hC,ht,ht',hr⟩ := single_correction hn hp
  refine ⟨c,C,hc,hC,ht,ht',?_⟩
  intro r w hw σ K hσ hK hk
  have hp₁ := one_lt_of_pConf_lt hp
  obtain ⟨R,h,hstep⟩ := hr (excess p w) w r (excess_continuous hp₁ hw.regular)
    hw.regular.continuousOn (hw.outside hp₁) hw.pos hw.initial hw.tail σ K hσ hK hk
  exact ⟨R,h,hstep,hstep.next hw,hstep.traces hw,
    fun _ ht₀ x => hstep.excess_half hw ht₀ x,hstep.excess_decay hw⟩

end Strauss.High.Grid
end
