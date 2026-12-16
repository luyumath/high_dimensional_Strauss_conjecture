module

public import Strauss.Ten.GradientCoordinates

/-! Time-uniform bounds for the gradient of the sine term and the derivative of the cosine term. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {h k g : L2 n} {F : ℝ → L2 n}

theorem sine_factor_bound (t : ℝ) (η : Space n) :
    ‖(‖xi η‖ : ℂ) * waveSinSymbol t η‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact freq_sine_le_one t η

theorem grad_gain_le (t : ℝ) (k : L2 n) : ‖gradOp (gainOp t k)‖ ≤ ‖k‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gradOp_ae (gainOp t k),gainOp_ae t k] with η ha hb
  rw [ha,hb,gainSymbol,← mul_assoc,← mul_assoc,gradRatio_cancel,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (sine_factor_bound t η)

theorem grad_gain_bound (t : ℝ) :
    ‖gradOp (n := n) ∘L gainOp t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k ↦
    (grad_gain_le t k).trans_eq (one_mul _).symm

theorem lap_symbol_angular (η : Space n) : laplacianSymbol η = -(‖xi η‖ ^ 2) := by
  rw [laplacianSymbol_apply,norm_xi]
  ring

theorem sin_lap_le (hh : MemHs (σ+1) h) (hg : MemHs σ g) (he : HasLap h g) (t : ℝ) :
    ‖sinOp t (hsValue σ g)‖ ≤ hsGradNorm σ h := by
  unfold hsGradNorm
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [sinOp_ae t (hsValue σ g),hsValue_ae hg,gradValue_ae hh,
    (Lp.laplacian_toTemperedDistribution_eq_iff h g).mp he] with η ha hb hc hd
  rw [ha,hb,hc,hd,smul_eq_mul,lap_symbol_angular,Complex.ofReal_neg,Complex.ofReal_pow]
  have hmul (a b c d : ℂ) : a * (b * (-(c ^ 2) * d)) = -(c*a)*(c*(b*d)) := by ring
  rw [hmul,norm_mul,norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (sine_factor_bound t η)

end Strauss.Ten
