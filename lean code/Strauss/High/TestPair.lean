module

public import Strauss.High.UniformPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spatial dual norm of a test and the linear term in the weak identity. -/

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


theorem test_cone (ψ : SpacetimeTest n) :
    ∃ R : ℝ, ∀ t ≥ 0, ∀ x : Space n, t+R < ‖x‖ → ψ (t,x) = 0 := by
  obtain ⟨R,_,hR⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall_lt 0 0
  refine ⟨R,?_⟩
  intro t ht x hx
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hm : ‖x‖ ≤ R := (norm_snd_le (t,x)).trans (mem_closedBall_zero_iff.mp (hR h))
  exact hx.not_ge (hm.trans (le_add_of_nonneg_left ht))

theorem test_dual_bound (hp' : 1 < p) (ψ : SpacetimeTest n) (T : ℝ) :
    letI : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
      ⟨ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent hp').symm.lt.le⟩
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, ‖sliceLp (Real.conjExponent p) ψ t‖ ≤ A := by
  let : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent hp').symm.lt.le⟩
  obtain ⟨R,hR⟩ := test_cone ψ
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (sliceLp_continuousOn (d := Real.conjExponent p) ψ.continuous.continuousOn hR T)
  exact ⟨max A 0,le_max_right _ _,fun t ht => (hA t ht).trans (le_max_left _ _)⟩

theorem holder_test {z : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    {f : Space n → ℝ} (hp' : 1 < p) (ψ : SpacetimeTest n) (ht : 0 ≤ t)
    (hf : ⇑z =ᵐ[volume] f) :
    Integrable (fun x => f x * ψ (t,x)) ∧
    ‖∫ x, f x * ψ (t,x)‖ ≤ ‖z‖ * ‖sliceLp (Real.conjExponent p) ψ t‖ := by
  let : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (Real.conjExponent p)) 1 :=
    (Real.HolderConjugate.conjExponent hp').ennrealOfReal
  obtain ⟨R,hR⟩ := test_cone ψ
  have he := sliceLp_ae ψ.continuous.continuousOn hR ht (Real.conjExponent p)
  have hf' := MemLp.ae_eq hf (Lp.memLp z)
  have hψ := MemLp.ae_eq he (Lp.memLp _)
  have hi : Integrable (fun x => f x * ψ (t,x)) := hf'.integrable_mul hψ
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  have hm := lpNorm_mul_le (s := 1) hf' hψ
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,
    Lp.lpNorm_eq_norm_of_ae_eq _ hf,Lp.lpNorm_eq_norm_of_ae_eq _ he] at hm
  exact hm

end Strauss.High.Grid
end
