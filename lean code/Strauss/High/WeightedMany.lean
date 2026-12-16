module

public import Strauss.High.WeightedDistance
public import Strauss.High.ManySequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sequence of pairwise different weak solutions with the same data, support and local exponent. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {p a b : ℝ}

theorem weighted_many_sequences (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsWeightedSupersolution p r (weight a b) w₀ →
    ∀ (ε : ℝ) (f g : SpatialTest n), (∀ x, w₀ (0,x) = ε * f x) →
    (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) →
    (∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < weightedExcess p (weight a b) w₀ (t,x)) →
    ∃ (τ : ℕ → Ioc (0 : ℝ) 1)
      (S : ∀ i, WeightedCorrectionSequence p h (weight a b) r (τ i : ℝ) c C w₀)
      (u : ℕ → Weak.SolutionCurve n p (q p h)),
    (τ 0 : ℝ) = 1 ∧
    (∀ i, (S i).ConvergesTo (u i) ∧
      WeakSolution p ε f g (weight a b) (u i).value ∧
      (u i).Regular ∧ (u i).Supported r ∧ (u i).HasData ε f g ∧
      ContDiffOn ℝ 1 (u i).inLq time ∧ EqOn (derivWithin (u i).inLq time) (u i).velocity time ∧
      ((fun x : Space n => derivWithin (u i).inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ExactLp p (u i).value ∧
      ((∀ t : ℝ, 0 ≤ t → ∀ x : Space n, 0 ≤ w₀ (t,x)) → 0 < w₀ (1,0) →
        (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := weighted_weak_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro a b ha hb r w₀ hw ε f g hf hg hE
  choose S v hv using (fun κ : Ioc (0 : ℝ) 1 =>
    hseq a b ha hb r w₀ hw ε f g hf hg κ κ.property.1 κ.property.2)
  have hr (a) := (hv a).2.2.1
  have hs (a) := (hv a).2.2.2.1
  have he (a) : ExactLp p (v a).value := by
    obtain ⟨hl,_,hu,_,_,_,_,_,hlocal⟩ := hv a
    exact hl.exactLp hu hE hlocal
  obtain ⟨τ,hzero,hd⟩ :=
    weighted_separate_slices (isWeight_weight n ha hb) hw hC hθ hθ' hE v S (fun a => (hv a).1) hr hs he
  refine ⟨τ,fun i => S (τ i),fun i => v (τ i),hzero,?_,hd⟩
  intro i
  obtain ⟨hl,hwk,hu,hsu,hdata,hc₁,ht,hv₀,_⟩ := hv (τ i)
  exact ⟨hl,hwk,hu,hsu,hdata,hc₁,ht,hv₀,he (τ i),hl.nonnegative_nonzero hu⟩

end Strauss.High.Grid
end
