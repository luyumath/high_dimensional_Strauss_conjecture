module

public import Strauss.High.WeakFromTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half-line weak limit lemma with a continuous weight, for any space dimension. -/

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



variable [Fact (1 ≤ ENNReal.ofReal p)]
variable {F : ℕ → ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
variable {y : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

theorem weak_pass
    (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hw : ∀ j, ContDiffOn ℝ 2 (wseq j) (forwardDomain n))
    (hf : ∀ j x, wseq j (0,x) = ε * f x)
    (hg : ∀ j x, derivWithin (fun t => wseq j (t,x)) time 0 = ε * g x)
    (hF : ∀ j, Weak.RepresentsOn p time (F j) (wseq j))
    (hU : Weak.RepresentsOn p time y U)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict U))
    (hy : ContinuousOn y time) (hl : ∀ T : ℝ, 0 < T → TendstoUniformlyOn F y atTop (Icc 0 T))
    (he : ∀ T : ℝ, 0 < T → Tendsto
      (fun j => ∫⁻ z, ‖forwardWave (wseq j) z - W z * |wseq j z|^p‖ₑ
        ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) atTop (𝓝 0)) :
    WeakSolution p ε f g W U := by
  refine weak_of_error_pair hp' hW hw hf hg hm (hU.localPower hp'.le hm hy)
    (tendsto_pair_integral hp' hW (fun j => (hw j).continuousOn) hF hU hm hy hl) ?_
  intro T hT ψ
  have hW' : ContinuousOn W (forwardDomain n) := hW.1.mono fun _ hy => ⟨hy,mem_univ _⟩
  exact error_pair_zero
    (D := fun j z => forwardWave (wseq j) z - W z * |wseq j z|^p)
    (fun j => (forwardWave_continuous (hw j)).sub
      (hW'.mul ((hw j).continuousOn.abs.rpow_const fun _ _ => Or.inr (zero_le_one.trans hp'.le))))
    (he T hT) ψ

end Strauss.High.Grid
end
