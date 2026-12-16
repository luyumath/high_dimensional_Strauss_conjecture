module

public import Strauss.High.WeightedBound
public import Strauss.High.WeakPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full error tends to zero on every finite time slab. -/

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
variable {T : ℝ} (s : WeightedCorrectionSequence p hp W r σ c C w₀)

theorem WeightedCorrectionSequence.error_slab (hW : IsWeight W)
    (hT : 0 ≤ T) (j : ℕ) :
    (∫⁻ z, ‖weightedExcess p W (s.value j) z‖ₑ
        ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) ≤
      ENNReal.ofReal (T * (Real.exp T * ((1 - cOne p c / 4)^j *
        maxMass (total (weightedExcess p W w₀))))) := by
  let B := Real.exp T * ((1 - cOne p c / 4)^j * maxMass (total (weightedExcess p W w₀)))
  have hw := (s.valid j).upper
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∫⁻ x, ‖weightedExcess p W (s.value j) (t,x)‖ₑ) ≤ ENNReal.ofReal B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hi := slice_integrable (weightedExcess_continuous hp hW hw.regular)
      (hw.outside hp) ht.1
    have h := (s.geomres hW ht.1 ht.2 j).1.trans (s.geomres hW ht.1 ht.2 j).2
    rw [IsWeightedSupersolution.errorLp_norm] at h
    have eq : (fun x => ‖weightedExcess p W (s.value j) (t,x)‖ₑ) =
        (fun x => ENNReal.ofReal (weightedExcess p W (s.value j) (t,x))) := by
      funext x
      rw [← ofReal_norm, Real.norm_of_nonneg (hw.pos t ht.1 x)]
    rw [eq, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (hw.pos t ht.1))]
    exact ENNReal.ofReal_le_ofReal h
  refine (lintegral_prod_le _).trans ((lintegral_mono_ae hbound).trans_eq ?_)
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hT, mul_comm]

theorem WeightedCorrectionSequence.error_limit (hW : IsWeight W)
    (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (T : ℝ) (hT : 0 < T) :
    Tendsto (fun j => ∫⁻ z, ‖weightedExcess p W (s.value j) z‖ₑ
      ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hθ'.le) (sub_lt_self 1 hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (s.error_slab hW hT.le)
  simpa only [Function.comp_def,zero_mul,mul_zero,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((h.mul_const (maxMass (total (weightedExcess p W w₀)))).const_mul (Real.exp T)).const_mul T)

end Strauss.High.Grid
end
