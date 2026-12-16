module

public import Strauss.Ten.LinearEnergy

/-! The uniform M + M^p estimate for the nonlinear solution in §5.3(3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

variable {ε : ℝ} {v : TenPath p h₂ h₃}

theorem force_real_bound (hM : 0 ≤ M) (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hm : pathSize p h₂ h₃ v forwardTime ≤ ENNReal.ofReal M) :
    (timeHs (s p h₂ h₃) (pathForce p h₂ h₃ v) forwardTime).toReal ≤
      tenC₁ p h₂ h₃ * M ^ p := by
  have hc := (tenC₁_pos p h₂ h₃).le
  have hp := zero_le_two.trans h₂
  have he := (integral_forcing p h₂ h₃ hv).2.2.trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow hm hp) _)
  rw [ENNReal.ofReal_rpow_of_nonneg hM hp,← ENNReal.ofReal_mul hc] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hc (Real.rpow_nonneg hM p)))

theorem data_le_radius (f g : L2 10) (he : 0 ≤ ε) :
    dataSize (s p h₂ h₃) ((ε:ℂ) • f) ((ε:ℂ) • g) ≤ tenRadius p h₂ h₃ ε f g := by
  have hd := mul_nonneg he (dataSize_nonneg (s p h₂ h₃) f g)
  rw [dataSize,hsNorm_real_smul _ he,hsNorm_real_smul _ he,← mul_add]
  unfold tenRadius ballRadius
  rw [mul_assoc (2 * tenC₀ p h₂ h₃)]
  exact le_mul_of_one_le_left hd (one_le_mul_of_one_le_of_one_le one_le_two (tenC₀_ge p h₂ h₃))

theorem ten_energy {f g a : L2 10} (he : 0 ≤ ε)
    (hf : MemHs (s p h₂ h₃+1) f) (hg : MemHs (s p h₂ h₃) g)
    (ha : MemHs (s p h₂ h₃) a) (hl : HasLap ((ε:ℂ) • f) a)
    (hv : IsIntegralPath p h₂ h₃ ((ε:ℂ) • f) ((ε:ℂ) • g) v forwardTime)
    (hm : pathSize p h₂ h₃ v forwardTime ≤ ENNReal.ofReal (tenRadius p h₂ h₃ ε f g)) :
    timeEnergy (s p h₂ h₃) (iterateField p h₂ h₃ ((ε:ℂ) • f) ((ε:ℂ) • g) v)
      (linearVelocity a ((ε:ℂ) • g) (pathForce p h₂ h₃ v)) ≤
      2 * tenC₁ p h₂ h₃ * (tenRadius p h₂ h₃ ε f g + (tenRadius p h₂ h₃ ε f g) ^ p) := by
  have hd := data_le_radius p h₂ h₃ f g he
  have hM := (dataSize_nonneg _ _ _).trans hd
  have hF := force_real_bound p h₂ h₃ hM hv hm
  apply (linear_energy (ten_s_pos p h₂ h₃).le (memHs_real_smul hf ε)
    (memHs_real_smul hg ε) ha hl (integral_forcing p h₂ h₃ hv).1).trans
  rw [mul_assoc 2,mul_add (tenC₁ p h₂ h₃)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hd.trans (le_mul_of_one_le_left hM (tenC₁_ge p h₂ h₃))) hF) zero_le_two

end Strauss.Ten
