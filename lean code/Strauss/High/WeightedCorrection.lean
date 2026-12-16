module

public import Strauss.High.WeightedReduction
public import Strauss.High.OneCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One weighted correction with simultaneous estimates, uniformly in both weights. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}

theorem single_weighted_correction (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (E w : ℝ × Space n → ℝ) (r : ℝ),
      ContinuousOn E {y | 0 ≤ y.1} → ContinuousOn w {y | 0 ≤ y.1} →
      (∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0) →
      (∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) → (∀ x, E (0,x) = 0) →
      Tendsto (weighted (total E)) atTop (𝓝 0) →
      ∀ (σ : ℝ) (K : Set (ℝ × Space n)), 0 < σ → IsCompact K → K ⊆ positive E →
      ∃ R v, WeightedReduction p (one_lt_of_pConf_lt hp) (weight a b) σ c C E w K R v := by
  have hp₁ := one_lt_of_pConf_lt hp
  obtain ⟨δ,c,C,hδ,hc,hC,hpatch⟩ := positive_patch hn hp
  obtain ⟨_,_,_,_,_,_,ht,ht'⟩ := rates hp₁ (half_pos hc) hC
  refine ⟨c/2,C,half_pos hc,hC,ht,ht',?_⟩
  intro a b ha hb E w r he hw hout hpos hz htail σ K hσ hK hk
  exact weighted_reduce_of_patches ha hb hp₁ hc hC hδ hpatch he hw hout hpos hz htail hσ hK hk

end Strauss.High.Grid
end
