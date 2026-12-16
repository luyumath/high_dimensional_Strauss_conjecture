module

public import Strauss.High.UniformPair
public import Strauss.High.TimeIntegral
public import Strauss.Weak.Formulation
public import Strauss.Weak.TestDerivatives
public import PDE.Analysis.MeasureTheory.Lp.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut the time integral off above the support of the test. There is no cutoff at the initial slice. -/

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


theorem local_power_continuous (hw : ContinuousOn w (forwardDomain n)) (p : ℝ) :
    Weak.LocalPower p w := by
  intro T R _ _
  let K := Icc (0 : ℝ) T ×ˢ closedBall (0 : Space n) R
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn w K := hw.mono (fun _ hz => hz.1.1)
  rw [spaceTimeMeasure_eq]
  exact hc.memLp_of_subset_isCompact hk hk.measurableSet (Subset.refl _)

theorem integrable_pair
    (hp' : 1 < p) (hW : Weak.IsWeight W) (hU : Weak.LocalPower p U)
    (ψ : SpacetimeTest n) (T : ℝ) :
    IntegrableOn (fun t => ∫ x, Weak.residual p W U ψ (t,x)) (Icc 0 T) := by
  have hi : IntegrableOn (fun t => ∫ x, Weak.residual p W U ψ (t,x)) time :=
    (hU.integrable_residual hp' hW ψ).integral_prod_left
  exact hi.mono_set (fun _ ht => ht.1)

theorem after_test (ψ : SpacetimeTest n) :
    ∃ T : ℝ, 0 < T ∧ (∀ z ∈ tsupport ψ, z.1 < T) ∧
      ∀ z ∈ tsupport (Weak.wave ψ), z.1 < T := by
  obtain ⟨A,hA,ha⟩ := Weak.exists_time_above_support ψ
  obtain ⟨B,_,hb⟩ := Weak.exists_time_above_support (Weak.wave ψ)
  exact ⟨max A B,hA.trans_le (le_max_left _ _),
    fun z hz => (ha z hz).trans_le (le_max_left _ _),
    fun z hz => (hb z hz).trans_le (le_max_right _ _)⟩

theorem restrict_pair
    (hp' : 1 < p) (hW : Weak.IsWeight W) (hU : Weak.LocalPower p U)
    (ψ : SpacetimeTest n)
    (hψ : ∀ z ∈ tsupport ψ, z.1 < T) (hbox : ∀ z ∈ tsupport (Weak.wave ψ), z.1 < T) :
    (∫ z, Weak.residual p W U ψ z ∂spaceTimeMeasure n) =
      ∫ t in Icc 0 T, ∫ x, Weak.residual p W U ψ (t,x) := by
  refine (hU.integral_residual hp' hW ψ).trans ?_
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (show Icc 0 T ⊆ time from fun _ ht => ht.1)
  intro t ht
  have ht' : T < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
  have hv (x : Space n) : ψ (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => ht'.not_ge (hψ _ hx).le)
  have hd (x : Space n) : Weak.wave ψ (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => ht'.not_ge (hbox _ hx).le)
  simp only [hv,hd,mul_zero,sub_zero,integral_zero]

end Strauss.High.Grid
end
