module

public import Strauss.High.WeightedWeak
public import Strauss.High.ZeroData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local failure of higher integrability and the zero-data conclusion. -/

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
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {s : WeightedCorrectionSequence p hp W r σ c C w₀}

theorem WeightedCorrectionSequence.ConvergesTo.patch_below (hl : s.ConvergesTo u)
    (hu : u.Regular) (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, ∀ j, 0 ≤ s.patch j (t,x) ∧
      s.patch j (t,x) ≤ u.value (t,x) - w₀ (t,x) := by
  have he := corrections_le_limit
    (w := fun j x => s.value j (t,x)) (h := fun j x => s.patch j (t,x))
    (s.value_ae ht p) (hu.repP t ht) ((hl.position t).tendsto_at ⟨ht,le_rfl⟩)
    (fun j x => congrFun (s.add j) (t,x)) (fun j x => (s.control j).pos (t,x))
  simpa only [s.start] using he

theorem WeightedCorrectionSequence.ConvergesTo.above_start (hl : s.ConvergesTo u)
    (hu : u.Regular) (ht : 0 ≤ t) : ∀ᵐ x ∂volume, w₀ (t,x) ≤ u.value (t,x) :=
  (hl.patch_below hu ht).mono fun _ hx => sub_nonneg.mp ((hx 0).1.trans (hx 0).2)

theorem WeightedCorrectionSequence.ConvergesTo.exactLp (hl : s.ConvergesTo u)
    (hu : u.Regular)
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < weightedExcess p W w₀ (t,x))
    (hlocal : ∀ t : ℝ, 0 < t → ∀ (y : Space n) (ρ : ℝ),
        (ball y ρ ∩ {x | 0 < weightedExcess p W w₀ (t,x)}).Nonempty →
        ∀ η : ℝ, 0 < η →
          Tendsto (fun j => ∫ x in ball y ρ, s.patch j (t,x) ^ (p+η)) atTop atTop) :
    ExactLp p u.value :=
  exactLp_of_corrections (h := fun j => s.patch j) (w := w₀) hp
    (fun _ ht => slice_cont s.initial.regular.continuousOn ht.le)
    (fun _ ht => slice_support s.initial.cone ht.le) hE
    (fun _ ht j => (hl.patch_below hu ht.le).mono (fun _ hx => hx j)) hlocal

theorem WeightedCorrectionSequence.ConvergesTo.nonnegative_nonzero (hl : s.ConvergesTo u)
    (hu : u.Regular)
    (hn : ∀ t : ℝ, 0 ≤ t → ∀ x : Space n, 0 ≤ w₀ (t,x))
    (hpos : 0 < w₀ (1,0)) :
    u.NonnegativeNonzero := by
  have he (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂volume, w₀ (t,x) ≤ u.inLp t x := by
    filter_upwards [hl.above_start hu ht,hu.repP t ht] with x hx hz
    exact hx.trans_eq hz
  refine ⟨fun t ht => (he t ht).mono fun x hx => (hn t ht x).trans hx,
    1,zero_le_one,?_⟩
  intro hu₀
  have hz : (fun x => w₀ (1,x)) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    have h := he 1 zero_le_one
    rw [hu₀] at h
    filter_upwards [h, (Lp.coeFn_zero (E := ℝ) (p := ENNReal.ofReal p)
      (μ := (volume : Measure (Space n))))] with x hx hzero
    exact le_antisymm (hx.trans_eq hzero) (hn 1 zero_le_one x)
  have hc := slice_cont s.initial.regular.continuousOn (t := 1) zero_le_one
  have h := (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℝ)))).mp hz
  exact hpos.ne' (congrFun h 0)

end Strauss.High.Grid
end
