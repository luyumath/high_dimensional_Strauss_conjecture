module

public import Strauss.Ten.TenNorm

/-! Zero data give zero forcing and the zero field at every nonnegative time. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

theorem hsNorm_zero_data (σ : ℝ) (n : ℕ) : hsNorm σ (0 : L2 n) = 0 := by
  simpa only [Complex.ofReal_zero,zero_smul,zero_mul] using
    hsNorm_real_smul σ (le_refl (0 : ℝ)) (0 : L2 n)

theorem duhamel_ae_zero {n : ℕ} {F : ℝ → L2 n} {t : ℝ} (ht : 0 ≤ t)
    (hF : F =ᵐ[forwardTime] 0) : duhamel F t = 0 := by
  rw [duhamel_retarded F ht]
  apply integral_eq_zero_of_ae
  filter_upwards [hF] with τ hτ
  simp only [retardedWave,hτ,Pi.zero_apply,wave_zero_data,ite_self]

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem tenRadius_zero (ε : ℝ) : tenRadius p h₂ h₃ ε 0 0 = 0 := by
  rw [tenRadius,ballRadius,dataSize,hsNorm_zero_data,hsNorm_zero_data,add_zero,mul_zero]

theorem force_zero_ball (v : TenBall p h₂ h₃ 0) :
    pathForce p h₂ h₃ v.val =ᵐ[forwardTime] 0 := by
  have hv := ball_besov p h₂ h₃ le_rfl v
  have hz : ⇑v.val =ᵐ[forwardTime] 0 := by
    rw [ball_radius_zero p h₂ h₃ v]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [pathForce_ae p h₂ h₃ hv,hz] with t ht ht'
  refine Lp.ext (ht.trans ?_)
  rw [ht',Pi.zero_apply,Pi.zero_apply]
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [Lp.coeFn_zero ℂ (eRho0 p h₂ h₃) (volume : Measure (Space 10))] with x hx
  rw [Function.comp_apply,hx,Pi.zero_apply,powerValue,norm_zero,Real.zero_rpow
    (two_pos.trans_le h₂).ne',Complex.ofReal_zero]

theorem zero_data_field {M ε t : ℝ} (v : TenBall p h₂ h₃ M)
    (hM : M = tenRadius p h₂ h₃ ε 0 0) (ht : 0 ≤ t) :
    iterateField p h₂ h₃ ((ε : ℂ) • 0) ((ε : ℂ) • 0) v.val t = 0 := by
  rw [tenRadius_zero] at hM
  subst M
  rw [smul_zero,iterateField,linearField_eq,Pi.add_apply,wave_zero_data,
    duhamel_ae_zero ht (force_zero_ball p h₂ h₃ v),add_zero]

end Strauss.Ten
