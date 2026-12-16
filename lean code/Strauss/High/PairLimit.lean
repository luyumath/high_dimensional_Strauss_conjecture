module

public import Strauss.High.TimeRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passage to the limit on the left of the weak identity. The initial terms are treated separately. -/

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


variable [Fact (1 ≤ ENNReal.ofReal p)]
variable {F : ℕ → ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
variable {y : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

theorem tendsto_pair_integral
    (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hw : ∀ j, ContinuousOn (wseq j) (forwardDomain n))
    (hF : ∀ j, Weak.RepresentsOn p time (F j) (wseq j))
    (hU : Weak.RepresentsOn p time y U)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U))
    (hy : ContinuousOn y time) (hl : ∀ T : ℝ, 0 < T → TendstoUniformlyOn F y atTop (Icc 0 T))
    (ψ : SpacetimeTest n) :
    Tendsto (fun j => ∫ z, Weak.residual p W (wseq j) ψ z ∂spaceTimeMeasure n)
      atTop (𝓝 (∫ z, Weak.residual p W U ψ z ∂spaceTimeMeasure n)) := by
  obtain ⟨T,hT,hψ,hbox⟩ := after_test ψ
  have hs : Icc 0 T ⊆ time := fun _ ht => ht.1
  have hu := hU.localPower hp'.le hm hy
  have hw' (j : ℕ) := local_power_continuous (hw j) p
  have he := uniform_pair (wseq := wseq) (U := U) hp' hW
    (fun j t ht => hF j t (hs ht)) (fun t ht => hU t (hs ht)) (hy.mono hs) (hl T hT) ψ
  have h := integral_uniform_limit (isCompact_Icc.measure_lt_top.ne)
    (fun j => integrable_pair hp' hW (hw' j) ψ T) (integrable_pair hp' hW hu ψ T) he
  rw [restrict_pair hp' hW hu ψ hψ hbox]
  exact h.congr' (Eventually.of_forall fun j => (restrict_pair hp' hW (hw' j) ψ hψ hbox).symm)

variable [Fact (1 ≤ ENNReal.ofReal (q p hp))]
variable {s : CorrectionSequence p hp r σ c C w₀}

theorem CorrectionSequence.ConvergesTo.pair_limit (hl : s.ConvergesTo u) (hu : u.Regular)
    (hW : Weak.IsWeight W) (ψ : SpacetimeTest n) :
    Tendsto (fun j => ∫ z, Weak.residual p W (s.value j) ψ z ∂spaceTimeMeasure n)
      atTop (𝓝 (∫ z, Weak.residual p W u.value ψ z ∂spaceTimeMeasure n)) :=
  tendsto_pair_integral (F := fun j => sliceLp p (s.value j)) hp hW
    (fun j => (s.valid j).upper.regular.continuousOn)
    (fun j t ht => (s.value_ae (t := t) ht p j).symm)
    hu.repP hu.measurable hu.continuousP (fun T _ => hl.position T) ψ

theorem CorrectionSequence.ConvergesTo.power_limit (hl : s.ConvergesTo u) (hu : u.Regular)
    (hW : Weak.IsWeight W) (T : ℝ) :
    TendstoUniformlyOn (fun j t =>
      ∫ x, |W (t,x) * |s.value j (t,x)|^p - W (t,x) * |u.value (t,x)|^p|)
      (fun _ => 0) atTop (Icc 0 T) :=
  uniform_weighted_power hp hW (fun j t ht => (s.value_ae (t := t) ht.1 p j).symm)
    (fun t ht => hu.repP t ht.1) (hu.continuousP.mono (fun _ ht => ht.1)) (hl.position T)

end Strauss.High.Grid
end
