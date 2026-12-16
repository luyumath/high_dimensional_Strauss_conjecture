module

public import Strauss.Ten.UnitSymbol

/-! Plancherel bound, adjoint and composition for the localized propagator of 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


namespace IsWaveCut
variable {χ : Space 10 → ℝ} (hc : IsWaveCut χ)

def multiplier (hc : IsWaveCut χ) (t : ℝ) : Lp ℂ ⊤ (volume : Measure (Space 10)) :=
  (hc.symbol t).toLp ⊤

def propagator (hc : IsWaveCut χ) (t : ℝ) : L2 10 →L[ℂ] L2 10 :=
  Lp.fourierMultiplierCLM ℂ (hc.multiplier t)

theorem coe_multiplier (t : ℝ) : ⇑(hc.multiplier t) =ᵐ[volume] ⇑(hc.symbol t) :=
  (hc.symbol t).coeFn_toLp ⊤

theorem multiplier_star (t : ℝ) : star (hc.multiplier t) = hc.multiplier (-t) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hc.multiplier t),hc.coe_multiplier t,
    hc.coe_multiplier (-t)] with η hs ht hn
  rw [hs,Pi.star_apply,ht,hn,hc.symbol_star]

theorem multiplier_product (t τ : ℝ) :
    (hc.multiplier t • hc.multiplier τ : Lp ℂ ⊤ (volume : Measure (Space 10))) =
      hc.square.multiplier (t+τ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ⊤) (hc.multiplier t) (hc.multiplier τ),
    hc.coe_multiplier t,hc.coe_multiplier τ,hc.square.coe_multiplier (t+τ)] with η hm ht hτ hs
  rw [hm,Pi.smul_apply',smul_eq_mul,ht,hτ,hs,hc.symbol_product]

theorem multiplier_norm_le (t : ℝ) : ‖hc.multiplier t‖ ≤ ‖hc.multiplier 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hc.coe_multiplier t,hc.coe_multiplier 0] with η ht h₀
  rw [ht,h₀,hc.symbol_norm,hc.symbol_norm]

theorem propagator_bound (t : ℝ) : ‖hc.propagator t‖ ≤ ‖hc.multiplier 0‖ :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (hc.multiplier_norm_le t)

theorem propagator_fourier (t : ℝ) (f : L2 10) :
    𝓕 (hc.propagator t f) =ᵐ[volume] fun η ↦ hc.symbol t η * 𝓕 f η :=
  Lp.coeFn_fourier_fourierMultiplierCLM_toLp f ((hc.symbol t).memLp ⊤ volume)

theorem propagator_adjoint (t : ℝ) :
    ContinuousLinearMap.adjoint (hc.propagator t) = hc.propagator (-t) := by
  rw [propagator,Lp.adjoint_fourierMultiplierCLM,hc.multiplier_star]
  rfl

theorem propagator_product (t τ : ℝ) :
    hc.propagator t ∘L ContinuousLinearMap.adjoint (hc.propagator τ) =
      hc.square.propagator (t-τ) := by
  rw [hc.propagator_adjoint,propagator,propagator,Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
    hc.multiplier_product,sub_eq_add_neg]
  rfl

theorem ttstar_plancherel (t τ : ℝ) (f : L2 10) :
    ‖hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) f)‖ ≤
      ‖hc.square.multiplier 0‖ * ‖f‖ := by
  rw [← ContinuousLinearMap.comp_apply,hc.propagator_product]
  exact ((hc.square.propagator (t-τ)).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (hc.square.propagator_bound _) (norm_nonneg _))

end IsWaveCut

end Strauss.Ten
