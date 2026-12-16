module

public import Strauss.High.PositivePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One correction, uniform in the error, the scale and the prescribed compact set. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

/-- Sections 3.3–3.5 at the level of continuous E and w. The exact update is
`E + wave h − (|w+h|^p − |w|^p)`. The analytic identification with the error
of a C² function is separate. No single-cylinder hypothesis occurs here. -/
theorem single_correction (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (E w : ℝ × Space n → ℝ) (r : ℝ),
      ContinuousOn E {y | 0 ≤ y.1} → ContinuousOn w {y | 0 ≤ y.1} →
      (∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0) →
      (∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) → (∀ x, E (0,x) = 0) →
      Tendsto (weighted (total E)) atTop (𝓝 0) →
      ∀ (σ : ℝ) (K : Set (ℝ × Space n)), 0 < σ → IsCompact K → K ⊆ positive E →
      ∃ R v, Reduction p (one_lt_of_pConf_lt hp) σ c C E w K R v := by
  have hp₁ := one_lt_of_pConf_lt hp
  obtain ⟨δ,c,C,hδ,hc,hC,hpatch⟩ := positive_patch hn hp
  obtain ⟨_,_,_,_,_,_,ht,ht'⟩ := rates hp₁ hc hC
  refine ⟨c,C,hc,hC,ht,ht',?_⟩
  intro E w r he hw hout hpos hz htail σ K hσ hK hk
  exact reduce_of_patches hp₁ hc hC hδ hpatch he hw hout hpos hz htail hσ hK hk

end Strauss.High.Grid
end
