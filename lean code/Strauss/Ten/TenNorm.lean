module

public import Strauss.Ten.TenFixed

/-! The constant in (1.9) is fixed before the data, and both norms use the same field. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

def tenEmbedCost := (time_embed p h₂ h₃).choose

theorem tenEmbedCost_pos : 0 < tenEmbedCost p h₂ h₃ := (time_embed p h₂ h₃).choose_spec.1

def tenCp := (1 + tenEmbedCost p h₂ h₃) * (2 * tenC₀ p h₂ h₃)

theorem tenCp_pos : 0 < tenCp p h₂ h₃ :=
  mul_pos (add_pos zero_lt_one (tenEmbedCost_pos p h₂ h₃)) (mul_pos two_pos (tenC₀_pos p h₂ h₃))

def spacetimeSize (U : ℝ → L2 10) :=
  waveBesov U (s p h₂ h₃) (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime +
    waveBesov U (1/6) (ENNReal.ofReal p) (eRho1 p h₂ h₃) forwardTime

theorem higher_represents {v : TenPath p h₂ h₃} {U : ℝ → L2 10}
    (hv : InTenBesov p h₂ h₃ v μ) (he : Represents μ v U) :
    Represents μ (higherValue p h₂ h₃ ∘ v) U := by
  filter_upwards [ten_ae_point p h₂ h₃ hv,he] with t ht ht'
  exact (higher_point p h₂ h₃ ht).1.symm.trans ht'

theorem spacetime_estimate {v : TenPath p h₂ h₃} {U : ℝ → L2 10}
    (hv : InTenBesov p h₂ h₃ v forwardTime) (he : Represents forwardTime v U) :
    spacetimeSize p h₂ h₃ U ≤
      ENNReal.ofReal (1 + tenEmbedCost p h₂ h₃) * pathSize p h₂ h₃ v forwardTime := by
  have hu := higher_represents p h₂ h₃ hv he
  rw [spacetimeSize,← represents_timeBesov he _ (eRho0_ne_top p h₂ h₃),
    ← represents_timeBesov hu _ (eRho1_ne_top p h₂ h₃),
    ENNReal.ofReal_add zero_le_one (tenEmbedCost_pos p h₂ h₃).le,
    ENNReal.ofReal_one,add_mul,one_mul]
  exact add_le_add le_rfl ((time_embed p h₂ h₃).choose_spec.2 _ _ hv).1

theorem ten_bound {f g : L2 10} {ε : ℝ} {v : TenPath p h₂ h₃} {U : ℝ → L2 10}
    (hv : InTenBesov p h₂ h₃ v forwardTime) (he : Represents forwardTime v U)
    (hm : pathSize p h₂ h₃ v forwardTime ≤ ENNReal.ofReal (tenRadius p h₂ h₃ ε f g)) :
    spacetimeSize p h₂ h₃ U ≤ ENNReal.ofReal (tenCp p h₂ h₃ * ε * dataSize (s p h₂ h₃) f g) := by
  apply (spacetime_estimate p h₂ h₃ hv he).trans
  refine (mul_le_mul_right hm _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (add_nonneg zero_le_one (tenEmbedCost_pos p h₂ h₃).le)]
  unfold tenCp tenRadius ballRadius
  simp only [mul_assoc]

end Strauss.Ten
