module

public import Strauss.Ten.TenCosts
public import Strauss.Ten.WaveReal
public import Strauss.Ten.HsReal
public import Strauss.Ten.SmallRadius

/-! Exact scaling of the two data norms and the choice of ε₀ in §5.3. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ ε : ℝ} {f g : L2 n}

theorem memHs_real_smul (hf : MemHs σ f) (ε : ℝ) : MemHs σ ((ε : ℂ) • f) := by
  rw [← eHsSq_lt_top_iff, eHsSq_real_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((eHsSq_lt_top_iff _ _).mpr hf)

theorem eHsNorm_of_mem (hf : MemHs σ f) : eHsNorm σ f = ENNReal.ofReal (hsNorm σ f) := by
  rw [← eHsNorm_toReal, ENNReal.ofReal_toReal ((eHsNorm_lt_top_iff _ _).mpr hf).ne]

theorem AEReal_smul (hf : AEReal (⇑f)) (ε : ℝ) : AEReal (⇑((ε : ℂ) • f)) := by
  filter_upwards [Lp.coeFn_smul (ε : ℂ) f,hf] with x he hx
  rw [he,Pi.smul_apply,smul_eq_mul,Complex.mul_im,hx,Complex.ofReal_im,mul_zero,zero_mul,zero_add]

def dataSize (σ : ℝ) (f g : L2 n) := hsNorm (σ+1) f + hsNorm σ g

theorem dataSize_nonneg (σ : ℝ) (f g : L2 n) : 0 ≤ dataSize σ f g :=
  add_nonneg (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)

theorem scaled_size (hf : MemHs (σ+1) f) (hg : MemHs σ g) (he : 0 ≤ ε) :
    eHsNorm (σ+1) ((ε : ℂ) • f) + eHsNorm σ ((ε : ℂ) • g) =
      ENNReal.ofReal (ε * dataSize σ f g) := by
  rw [eHsNorm_of_mem (memHs_real_smul hf ε),eHsNorm_of_mem (memHs_real_smul hg ε),
    hsNorm_real_smul _ he,hsNorm_real_smul _ he,dataSize,mul_add,
    ENNReal.ofReal_add (mul_nonneg he (hsNorm_nonneg _ _)) (mul_nonneg he (hsNorm_nonneg _ _))]

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def tenRadius (ε : ℝ) (f g : L2 10) :=
  ballRadius (tenC₀ p h₂ h₃) ε (dataSize (s p h₂ h₃) f g)

def tenLimit := radiusLimit p (tenC₀ p h₂ h₃) (tenC₁ p h₂ h₃) (tenC₂ p h₂ h₃)

def tenEpsilon (f g : L2 10) :=
  epsilonLimit p (tenC₀ p h₂ h₃) (tenC₁ p h₂ h₃) (tenC₂ p h₂ h₃) (dataSize (s p h₂ h₃) f g)

theorem tenEpsilon_pos (f g : L2 10) : 0 < tenEpsilon p h₂ h₃ f g :=
  epsilonLimit_pos p (tenC₀_pos p h₂ h₃) (tenC₁_pos p h₂ h₃) (tenC₂_pos p h₂ h₃)
    (dataSize_nonneg _ _ _)

theorem tenRadius_le {f g : L2 10} (he : 0 < ε) (he' : ε < tenEpsilon p h₂ h₃ f g) :
    0 ≤ tenRadius p h₂ h₃ ε f g ∧ tenRadius p h₂ h₃ ε f g ≤ tenLimit p h₂ h₃ :=
  ballRadius_le (tenC₀_pos p h₂ h₃) (dataSize_nonneg _ _ _) he he'

theorem scaled_half {f g : L2 10} (hf : MemHs (s p h₂ h₃ + 1) f)
    (hg : MemHs (s p h₂ h₃) g) (he : 0 ≤ ε) :
    ENNReal.ofReal (tenC₀ p h₂ h₃) *
      (eHsNorm (s p h₂ h₃ + 1) ((ε : ℂ) • f) + eHsNorm (s p h₂ h₃) ((ε : ℂ) • g)) =
    ENNReal.ofReal (tenRadius p h₂ h₃ ε f g / 2) := by
  rw [scaled_size hf hg he,← ENNReal.ofReal_mul (tenC₀_pos p h₂ h₃).le]
  unfold tenRadius ballRadius
  congr 1
  ring

end Strauss.Ten
