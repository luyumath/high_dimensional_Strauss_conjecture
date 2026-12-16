module

public import Strauss.High.WeakSequence
public import Strauss.High.MassLimit
public import Strauss.High.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order on each time slice and failure of local higher integrability. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} {s : CorrectionSequence p hp r σ c C w₀}
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.patch_below (hl : s.ConvergesTo u)
    (hu : u.Regular) (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, ∀ j, 0 ≤ s.patch j (t,x) ∧
      s.patch j (t,x) ≤ u.value (t,x) - w₀ (t,x) := by
  have he := corrections_le_limit
    (w := fun j x => s.value j (t,x)) (h := fun j x => s.patch j (t,x))
    (s.value_ae ht p) (hu.repP t ht) ((hl.position t).tendsto_at ⟨ht,le_rfl⟩)
    (fun j x => congrFun (s.add j) (t,x)) (fun j x => (s.control j).pos (t,x))
  simpa only [s.start] using he

theorem CorrectionSequence.ConvergesTo.above_start (hl : s.ConvergesTo u)
    (hu : u.Regular) (ht : 0 ≤ t) : ∀ᵐ x ∂volume, w₀ (t,x) ≤ u.value (t,x) :=
  (hl.patch_below hu ht).mono fun _ hx => sub_nonneg.mp ((hx 0).1.trans (hx 0).2)

theorem CorrectionSequence.ConvergesTo.exactLp (hl : s.ConvergesTo u)
    (hu : u.Regular)
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < excess p w₀ (t,x))
    (hlocal : ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < excess p w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop) :
    ExactLp p u.value :=
  exactLp_of_corrections (h := fun j => s.patch j) (w := w₀) hp
    (fun _ ht => slice_cont s.initial.regular.continuousOn ht.le)
    (fun _ ht => slice_support s.initial.cone ht.le) hE
    (fun _ ht j => (hl.patch_below hu ht.le).mono (fun _ hx => hx j)) hlocal

end Strauss.High.Grid
end
