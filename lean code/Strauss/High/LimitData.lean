module

public import Strauss.High.RegularLimit
public import Strauss.High.HighLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial position in both spaces, initial velocity, and the forward derivative at zero. -/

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

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {u : Weak.SolutionCurve n p (q p hp)} {ε : ℝ} {f g : SpatialTest n}

theorem CorrectionSequence.ConvergesTo.hasData {s : CorrectionSequence p hp r σ c C w₀}
    (hl : s.ConvergesTo u) (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    u.HasData ε f g := by
  have h0 : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  exact ⟨(s.limit_initial ((hl.position 0).tendsto_at h0)).trans (Eventually.of_forall hf),
    (s.limit_initial ((hl.positionQ 0).tendsto_at h0)).trans (Eventually.of_forall hf),
    (s.limit_velocity ((hl.first 0).tendsto_at h0)).trans (Eventually.of_forall hg)⟩

theorem CorrectionSequence.limit_with_data [NeZero n]
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hf : ∀ x, w₀ (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w₀ (t,x)) time 0 = ε * g x) :
    ∃ z : Weak.SolutionCurve n p (q p hp), s.ConvergesTo z ∧ z.Regular ∧
      z.Supported r ∧ z.HasData ε f g ∧ ContDiffOn ℝ 1 z.inLq time ∧
      EqOn (derivWithin z.inLq time) z.velocity time ∧
      (fun x : Space n => derivWithin z.inLq time 0 x) =ᵐ[volume] fun x => ε * g x := by
  obtain ⟨z,hl,hr,hs⟩ := s.regular_limit hσ hC hθ hθ'
  have hd := hl.hasData hf hg
  exact ⟨z,hl,hr,hs,hd,hr.timeDeriv.1,hr.timeDeriv.2,hr.initial_velocity hd⟩

end Strauss.High.Grid
end
