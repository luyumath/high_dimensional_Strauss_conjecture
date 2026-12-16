module

public import Strauss.High.PowerDifference
public import Strauss.High.RegularSequence
public import Strauss.Weak.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted real powers on a fixed time slice, for prescribed representatives. -/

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


theorem represented_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {a : ENNReal} {z : Lp ℝ a μ} (h : ⇑z =ᵐ[μ] f) :
    (eLpNorm f a μ).toReal = ‖z‖ := by
  rw [toReal_eLpNorm]
  exact Lp.lpNorm_eq_norm_of_ae_eq z h

theorem integral_weighted_power {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g k : α → ℝ} {z y : Lp ℝ (ENNReal.ofReal p) μ}
    (hp' : 1 < p) (hA : 0 ≤ A) (hk : AEStronglyMeasurable k μ)
    (hk' : ∀ x, ‖k x‖ ≤ A) (hf : ⇑z =ᵐ[μ] f) (hg : ⇑y =ᵐ[μ] g) :
    (∫ x, |k x * |f x| ^ p - k x * |g x| ^ p| ∂μ) ≤
      A * p * (‖z‖ + ‖y‖)^(p-1) * ‖z-y‖ := by
  have hd : ⇑(z-y) =ᵐ[μ] fun x => f x - g x := (Lp.coeFn_sub z y).trans (hf.sub hg)
  have h := Reuse.integral_abs_mul_abs_rpow_sub_le hp' hA hk hk'
    (MemLp.ae_eq hf (Lp.memLp z)) (MemLp.ae_eq hg (Lp.memLp y))
  rwa [represented_norm hf,represented_norm hg,represented_norm hd] at h

theorem weighted_power_on_slice {z y : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (hp' : 1 < p) (hW : Weak.IsWeight W) (ht : 0 ≤ t)
    (hw : ⇑z =ᵐ[volume] fun x => w (t,x)) (hu : ⇑y =ᵐ[volume] fun x => U (t,x)) :
    (∫ x, |W (t,x) * |w (t,x)|^p - W (t,x) * |U (t,x)|^p|) ≤
      p * (‖z‖ + ‖y‖)^(p-1) * ‖z-y‖ := by
  have h : ContinuousOn W (forwardDomain n) := hW.1.mono fun _ hy => ⟨hy,mem_univ _⟩
  have h₁ (x : Space n) : ‖W (t,x)‖ ≤ 1 := by
    obtain ⟨ha,hb⟩ := hW.2 (t,x) ht
    rwa [Real.norm_of_nonneg ha.le]
  simpa only [one_mul] using integral_weighted_power hp' zero_le_one
    (slice_cont h ht).aestronglyMeasurable h₁ hw hu

end Strauss.High.Grid
end
