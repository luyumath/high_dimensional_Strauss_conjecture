module

public import Strauss.High.SliceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the L¹ distance on the domain of dependence with the full-space integral. -/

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

theorem restricted_distance {K : Set (Space n)} (hK : volume K < ⊤)
    {a b : Space n → ℝ} (f g : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)))
    (hf : ⇑f =ᵐ[volume] a) (hg : ⇑g =ᵐ[volume] b)
    (hz : ∀ᵐ x ∂volume, x ∉ K → a x = b x) :
    (∫ x, ‖a x - b x‖) = dist ((Reuse.LpToL1RestrictCLM (𝕜 := ℝ) K hK) f) ((Reuse.LpToL1RestrictCLM (𝕜 := ℝ) K hK) g) := by
  have hz' : ∀ᵐ x ∂volume, x ∉ K → ‖a x - b x‖ = 0 :=
    hz.mono fun _ hx hy => by rw [hx hy,sub_self,norm_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz',dist_eq_norm,L1.norm_eq_integral_norm]
  have hf' := (Reuse.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) K hK f).trans (ae_restrict_of_ae hf)
  have hg' := (Reuse.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) K hK g).trans (ae_restrict_of_ae hg)
  symm
  apply integral_congr_ae
  exact ((Lp.coeFn_sub _ _).trans (hf'.sub hg')).mono fun _ hx => congrArg norm hx

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))] in
theorem zero_outside (hs : u.Supported r) (ht : t ∈ Icc 0 T)
    (hw : ∀ x, t + r < ‖x‖ → w (t,x) = 0) :
    ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space n) (T+r) → w (t,x) = u.inLp t x := by
  filter_upwards [hs t ht.1] with x hx hx'
  have h : t+r < ‖x‖ := (add_le_add_left ht.2 r).trans_lt
    (lt_of_not_ge fun he => hx' (mem_closedBall_zero_iff.mpr he))
  rw [hw x h]
  exact hx.symm.trans (indicator_of_mem (show x ∈ {y : Space n | t+r < ‖y‖} from h) _)

end Strauss.High.Grid
end
