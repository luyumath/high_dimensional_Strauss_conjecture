module

public import Strauss.High.SpatialByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration first in time. The test and its first derivative are free at time zero. -/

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


theorem slab_test_integrable (hw : ContinuousOn w (forwardDomain n))
    (ψ : SpacetimeTest n) (T : ℝ) :
    Integrable (fun z => w z * ψ z) ((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have hc : ContinuousOn w (Icc 0 T ×ˢ (univ : Set (Space n))) := hw.mono fun _ hz => hz.1.1
  have hk := (isClosed_Icc (a := (0 : ℝ)) (b := T)).prod
    (isClosed_univ (X := Space n))
  have hi := (locallyIntegrableOn_iff_locallyIntegrable_restrict
    (μ := (volume : Measure ℝ).prod (volume : Measure (Space n))) hk).mp
      (hc.locallyIntegrableOn hk.measurableSet)
  exact hi.integrable_smul_right_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport

theorem integrate_time_twice (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hf : ∀ x, w (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x)
    (hT : 0 < T) (hs : ∀ z ∈ tsupport ψ, z.1 < T) :
    (∫ z, w z * Weak.dt (Weak.dt ψ) z - forwardD (1,0) (forwardD (1,0) w) z * ψ z
      ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) = Weak.initialPairing ε f g ψ := by
  have hw' : ContDiffOn ℝ 1 w (forwardDomain n) := hw.of_le (by norm_num)
  have h₁ := forwardD_c1 hw (1,0)
  have h₂ := forwardD_continuous h₁ (1,0)
  have hi := (slab_test_integrable hw.continuousOn (Weak.dt (Weak.dt ψ)) T).sub
    (slab_test_integrable h₂ ψ T)
  have hsub : Icc 0 T ⊆ time := fun _ ht => ht.1
  have h := Weak.time_boundary_initial (w := w) (w₁ := forwardD (1,0) w)
    (w₂ := forwardD (1,0) (forwardD (1,0) w)) hT hs
    (fun x _ ht => (time_hasDerivWithin hw' ht.1 x).mono hsub)
    (fun x _ ht => (time_hasDerivWithin h₁ ht.1 x).mono hsub)
    (fun x => h₂.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ ht => ht.1))
    hf (fun x => (forwardD_initial hw' x).trans (hg x))
  refine (integral_prod_symm _ hi).trans ?_
  simpa only [intervalIntegral.integral_of_le hT.le,Pi.sub_apply,integral_Icc_eq_integral_Ioc] using h.2

end Strauss.High.Grid
end
