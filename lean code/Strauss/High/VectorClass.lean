module

public import Strauss.High.RegularSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Euclidean norm of the full spacetime derivative, with time in coordinate zero. -/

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

def axisLp (a : ENNReal) [Fact (1 ≤ a)] (i : Fin (n+1)) :
    Lp ℝ a (volume : Measure (Space n)) →L[ℝ]
      Lp (Space (n+1)) a (volume : Measure (Space n)) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin (n+1)) ℝ i)).compLpL
    a volume

def vectorLp {a : ENNReal} [Fact (1 ≤ a)]
    (F : Fin (n+1) → Lp ℝ a (volume : Measure (Space n))) :
    Lp (Space (n+1)) a (volume : Measure (Space n)) :=
  ∑ i, axisLp a i (F i)

theorem vectorLp_ae {a : ENNReal} [Fact (1 ≤ a)]
    (F : Fin (n+1) → Lp ℝ a (volume : Measure (Space n))) :
    ⇑(vectorLp F) =ᵐ[volume] fun x => (WithLp.toLp 2 fun i => F i x : Space (n+1)) := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have h : ∀ᵐ x ∂volume, ∀ i, axisLp a i (F i) x = F i x • b i :=
    ae_all_iff.mpr fun i => (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLpL (F i)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => axisLp a i (F i)), h]
    with x hx hx'
  exact hx.trans ((Finset.sum_congr rfl (fun i _ => hx' i)).trans
    (b.sum_repr (WithLp.toLp 2 fun i => F i x)))

theorem axisLp_le {a : ENNReal} [Fact (1 ≤ a)] (i : Fin (n+1))
    (v : Lp ℝ a (volume : Measure (Space n))) : ‖axisLp a i v‖ ≤ ‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have h : ‖axisLp a i‖ ≤ 1 := by
    refine (ContinuousLinearMap.norm_compLpL_le
      (ContinuousLinearMap.toSpanSingleton ℝ (b i))).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, b.orthonormal.norm_eq_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem vectorLp_sub_le {a : ENNReal} [Fact (1 ≤ a)]
    (F G : Fin (n+1) → Lp ℝ a (volume : Measure (Space n)))
    (he : ∀ i, ‖F i - ε • G i‖ ≤ A) :
    ‖vectorLp F - ε • vectorLp G‖ ≤ ((n : ℝ)+1)*A := by
  rw [vectorLp,vectorLp,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin (n+1)) : ‖axisLp a i (F i) - ε • axisLp a i (G i)‖ ≤ A := by
    rw [← map_smul, ← map_sub]
    exact (axisLp_le i _).trans (he i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end Strauss.High.Grid
end
