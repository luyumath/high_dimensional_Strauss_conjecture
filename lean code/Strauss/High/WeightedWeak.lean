module

public import Strauss.High.WeightedSlab
public import Strauss.High.WeakSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing to the limit with the original coefficient and error on the entire slab. -/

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
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ} {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {f g : SpatialTest n}

section
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {s : WeightedCorrectionSequence p hp W r σ c C w₀}
theorem WeightedCorrectionSequence.ConvergesTo.power_limit (hl : s.ConvergesTo u) (hu : u.Regular)
    (hW : Weak.IsWeight W) (T : ℝ) :
    TendstoUniformlyOn (fun j t =>
      ∫ x, |W (t,x) * |s.value j (t,x)|^p - W (t,x) * |u.value (t,x)|^p|)
      (fun _ => 0) atTop (Icc 0 T) :=
  uniform_weighted_power hp hW (fun j t ht => (s.value_ae (t := t) ht.1 p j).symm)
    (fun t ht => hu.repP t ht.1) (hu.continuousP.mono (fun _ ht => ht.1)) (hl.position T)

theorem WeightedCorrectionSequence.ConvergesTo.weak_solution
    (hl : s.ConvergesTo u) (hu : u.Regular) (hW : IsWeight W)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    WeakSolution p ε f g W u.value :=
  weak_pass (F := fun j => sliceLp p (s.value j)) (wseq := s.value) hp hW
    (fun j => (s.valid j).upper.regular)
    (fun j x => ((s.valid j).traces x).1.trans (hf x))
    (fun j x => ((s.valid j).traces x).2.trans (hg x))
    (fun j t ht => (s.value_ae (t := t) ht p j).symm)
    hu.repP hu.measurable hu.continuousP (fun T _ => hl.position T)
    (s.error_limit hW hθ hθ')

end

theorem weighted_weak_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsWeightedSupersolution p r (weight a b) w₀ →
    ∀ (ε : ℝ) (f g : SpatialTest n), (∀ x, w₀ (0,x) = ε * f x) →
    (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∃ (s : WeightedCorrectionSequence p h (weight a b) r σ c C w₀) (u : Weak.SolutionCurve n p (q p h)),
      s.ConvergesTo u ∧ WeakSolution p ε f g (weight a b) u.value ∧
      u.Regular ∧ u.Supported r ∧ u.HasData ε f g ∧
      ContDiffOn ℝ 1 u.inLq time ∧ EqOn (derivWithin u.inLq time) u.velocity time ∧
      ((fun x : Space n => derivWithin u.inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < weightedExcess p (weight a b) w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := weighted_regular_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro a b ha hb r w₀ hw ε f g hf hg σ hσ hσ'
  obtain ⟨s,u,hl,hu,hrest⟩ := hseq a b ha hb r w₀ hw ε f g hf hg σ hσ hσ'
  exact ⟨s,u,hl,hl.weak_solution hu (isWeight_weight n ha hb) hθ hθ' hf hg,hu,hrest⟩

end Strauss.High.Grid
end
