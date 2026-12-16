module

public import Strauss.Ten.DuhamelTrace
public import Strauss.Ten.TenMild

/-! The force and the support of every iterate starting from zero in §5.3(4). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}
variable {R t : ℝ} {v : TenPath p h₂ h₃}

def InCone (R : ℝ) (v : TenPath p h₂ h₃) : Prop :=
  ∀ᵐ τ ∂forwardTime, InRadius (R+τ) (⇑(v τ))

theorem force_cone (hv : InTenBesov p h₂ h₃ v forwardTime) (hs : InCone p h₂ h₃ R v) :
    ∀ᵐ τ ∂forwardTime, InRadius (R+τ) (⇑(pathForce p h₂ h₃ v τ)) := by
  filter_upwards [pathForce_ae p h₂ h₃ hv,hs] with τ hτ he
  filter_upwards [hτ,he] with x hx hx'
  intro hR
  rw [hx,Function.comp_apply,hx' hR,powerValue,norm_zero,
    Real.zero_rpow (two_pos.trans_le h₂).ne',Complex.ofReal_zero]

theorem iterate_radius (hR : 0 < R) (hh : InRadius R (⇑h)) (hk : InRadius R (⇑k))
    (hv : InTenBesov p h₂ h₃ v forwardTime) (hr : realPath v forwardTime)
    (hs : InCone p h₂ h₃ R v) (ht : 0 ≤ t) :
    InRadius (R+t) (⇑(iterateField p h₂ h₃ h k v t)) := by
  have hf := (ten_force p h₂ h₃ hv hr).1.restrict_time t
  have hd := duhamel_radius (ten_s_pos p h₂ h₃).le hR hf
    (ae_mono (closedTime_forward le_rfl) (force_cone p h₂ h₃ hv hs)) (right_mem_Icc.mpr ht)
  rw [iterateField,linearField_eq,Pi.add_apply]
  exact (wave_radius hR hh hk ht).add hd

theorem zero_cone (hM : 0 ≤ M) (R : ℝ) :
    InCone p h₂ h₃ R (ballZero p h₂ h₃ hM).val := by
  change InCone p h₂ h₃ R (⇑(0 : LowerPath p h₂ h₃))
  filter_upwards [Lp.coeFn_zero (TenPoint p h₂ h₃) (tenTime p h₂) forwardTime] with τ hτ
  rw [hτ,Pi.zero_apply]
  exact radius_zero _

theorem picard_cone (hR : 0 < R) (hh : InRadius R (⇑h)) (hk : InRadius R (⇑k))
    (hM : 0 ≤ M) {A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M}
    (hA : IsBallMap p h₂ h₃ h k A) (j : ℕ) :
    InCone p h₂ h₃ R (A^[j] (ballZero p h₂ h₃ hM)).val := by
  induction j with
  | zero => exact zero_cone p h₂ h₃ hM R
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let w := A^[j] (ballZero p h₂ h₃ hM)
    have ht : ∀ᵐ τ ∂forwardTime, 0 ≤ τ := ae_restrict_mem measurableSet_Ici
    filter_upwards [hA w,ht] with τ hτ hτ'
    exact (iterate_radius p h₂ h₃ hR hh hk (ball_besov p h₂ h₃ hM w) (ball_real p h₂ h₃ w)
      ih hτ').congr hτ.symm

end Strauss.Ten
