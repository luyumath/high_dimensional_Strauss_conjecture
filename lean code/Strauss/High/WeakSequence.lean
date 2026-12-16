module

public import Strauss.High.WeakPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unweighted correction sequence solves the weak equation with both prescribed traces. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}

section
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {s : CorrectionSequence p hp r σ c C w₀}

theorem CorrectionSequence.ConvergesTo.weak_solution (hl : s.ConvergesTo u) (hu : u.Regular)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    WeakSolution p ε f g (fun _ => 1) u.value := by
  have hW := Weak.isWeight_one n
  refine weak_of_error_pair hp hW (wseq := s.value) (fun j => (s.valid j).upper.regular)
    (fun j x => ((s.valid j).traces x).1.trans (hf x))
    (fun j x => ((s.valid j).traces x).2.trans (hg x))
    hu.measurable (hu.localPower hp) (hl.pair_limit hu hW) ?_
  intro T hT ψ
  simpa only [one_mul,excess] using s.excess_pair_zero hθ hθ' hT.le ψ

end

/-- Section 4.1 up to (1.3), starting from any admissible initial supersolution. -/
theorem weak_sequence (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < cOne p c / 4 ∧ cOne p c / 4 < 1 ∧
    ∀ (r : ℝ) (w₀ : ℝ × Space n → ℝ), IsSupersolution p r w₀ →
    ∀ (ε : ℝ) (f g : SpatialTest n), (∀ x, w₀ (0,x) = ε * f x) →
    (∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∃ (s : CorrectionSequence p h r σ c C w₀) (u : Weak.SolutionCurve n p (q p h)),
      s.ConvergesTo u ∧ WeakSolution p ε f g (fun _ => 1) u.value ∧
      u.Regular ∧ u.Supported r ∧ u.HasData ε f g ∧
      ContDiffOn ℝ 1 u.inLq time ∧ EqOn (derivWithin u.inLq time) u.velocity time ∧
      ((fun x : Space n => derivWithin u.inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
  obtain ⟨c,C,hc,hC,hθ,hθ',hseq⟩ := regular_sequence hn hp
  refine ⟨c,C,hc,hC,hθ,hθ',?_⟩
  intro r w₀ hw ε f g hf hg σ hσ hσ'
  obtain ⟨s,u,hl,hu,hrest⟩ := hseq r w₀ hw ε f g hf hg σ hσ hσ'
  exact ⟨s,u,hl,hl.weak_solution hu hθ hθ' hf hg,hu,hrest⟩

end Strauss.High.Grid
end
