module

public import Strauss.High.TestError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the two limits of the same pairing to the initial-value identity. -/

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

theorem weak_of_error_pair (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hw : ∀ j, ContDiffOn ℝ 2 (wseq j) (forwardDomain n))
    (hf : ∀ j x, wseq j (0,x) = ε * f x)
    (hg : ∀ j x, derivWithin (fun t => wseq j (t,x)) time 0 = ε * g x)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U))
    (hU : Weak.LocalPower p U)
    (hleft : ∀ ψ : SpacetimeTest n,
      Tendsto (fun j => ∫ z, Weak.residual p W (wseq j) ψ z ∂spaceTimeMeasure n)
        atTop (𝓝 (∫ z, Weak.residual p W U ψ z ∂spaceTimeMeasure n)))
    (herr : ∀ T : ℝ, 0 < T → ∀ ψ : SpacetimeTest n, Tendsto (fun j => ∫ t in Icc 0 T,
      ∫ x, (forwardWave (wseq j) (t,x) - W (t,x) * |wseq j (t,x)|^p) * ψ (t,x))
        atTop (𝓝 0)) :
    WeakSolution p ε f g W U := by
  refine ⟨hp',hW,hm,hU,?_⟩
  intro ψ
  obtain ⟨T,hT,hs,hbox⟩ := after_test ψ
  have right := (herr T hT ψ).const_add (Weak.initialPairing ε f g ψ)
  rw [add_zero] at right
  exact tendsto_nhds_unique (hleft ψ) (right.congr' (Eventually.of_forall fun j =>
    (approximate_identity hp' hW (hw j) (hf j) (hg j) hT hs hbox).symm))

end Strauss.High.Grid
end
