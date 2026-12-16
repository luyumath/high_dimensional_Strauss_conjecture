module

public import Strauss.High.WeightedRegular
public import Strauss.High.RegularSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One sequence provides both strong convergence and all the local higher moment lower bounds. -/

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

theorem weighted_regular_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsWeightedSupersolution p r (weight a b) w₀ →
    ∀ (ε : ℝ) (f g : SpatialTest n), (∀ x, w₀ (0,x) = ε * f x) →
    (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∃ (s : WeightedCorrectionSequence p h (weight a b) r σ c C w₀) (u : Weak.SolutionCurve n p (q p h)),
      s.ConvergesTo u ∧ u.Regular ∧ u.Supported r ∧ u.HasData ε f g ∧
      ContDiffOn ℝ 1 u.inLq time ∧ EqOn (derivWithin u.inLq time) u.velocity time ∧
      ((fun x : Space n => derivWithin u.inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < weightedExcess p (weight a b) w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := weighted_correction_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro a b ha hb r w₀ hw ε f g hf hg σ hσ hσ'
  obtain ⟨s⟩ := hseq a b ha hb r w₀ hw σ hσ
  obtain ⟨u,hu,hr,hs,hd,hc₁,he,hv⟩ :=
    s.limit_with_data ha hb hσ hC hθ hθ' (ε := ε) (f := f) (g := g) hf hg
  exact ⟨s,u,hu,hr,hs,hd,hc₁,he,hv, fun _ ht _ _ hB _ hη =>
    s.high_local (isWeight_weight n ha hb) (by omega) hc hC hθ hθ' hσ hσ' ht hB hη⟩

end Strauss.High.Grid
end
