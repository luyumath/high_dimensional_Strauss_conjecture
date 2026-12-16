module

public import Strauss.Ten.Indices
public import Strauss.Free.Wave
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The time kernel and exact integrability margin in Lemma 5.A7, including p = 2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

/-- Exponent after interpolation between the two spatial estimates. -/
def timeDecay := 4 * (1 - 2 / rho0 p h₂ h₃)

theorem time_margin :
    timeDecay p h₂ h₃ * p / 2 = 2 * (p+1) / 5 ∧
    6/5 ≤ timeDecay p h₂ h₃ * p / 2 ∧ (1:ℝ) < 6/5 := by
  have h := (waveIndices p h₂ h₃).1
  have hp : p ≠ 0 := (two_pos.trans_le h₂).ne'
  have hr : rho0 p h₂ h₃ ≠ 0 := (two_pos.trans (tenIndices p h₂ h₃).1).ne'
  have he : timeDecay p h₂ h₃ * p / 2 = 2 * (p+1) / 5 := by
    unfold timeDecay
    field_simp at h ⊢
    linarith
  exact ⟨he,by rw [he]; linarith,by norm_num⟩

theorem timeDecay_pos : 0 < timeDecay p h₂ h₃ := by
  obtain ⟨_,h,_⟩ := time_margin p h₂ h₃
  by_contra! hn
  have := mul_nonpos_of_nonpos_of_nonneg hn (two_pos.trans_le h₂).le
  linarith

def timeKernel (t : ℝ) : ℝ := (1 + |t|) ^ (-timeDecay p h₂ h₃)

theorem timeKernel_pos (t : ℝ) : 0 < timeKernel p h₂ h₃ t :=
  Real.rpow_pos_of_pos (by positivity) _

theorem continuous_timeKernel : Continuous (timeKernel p h₂ h₃) := by
  unfold timeKernel
  refine Continuous.rpow_const (continuous_const.add continuous_abs) (fun x ↦ Or.inl ?_)
  positivity

theorem timeKernel_memLp : MemLp (timeKernel p h₂ h₃) (ENNReal.ofReal p / 2) volume := by
  have hp := two_pos.trans_le h₂
  have hq := ENNReal.div_pos (ENNReal.ofReal_pos.mpr hp).ne' (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  refine (integrable_norm_rpow_iff (continuous_timeKernel p h₂ h₃).aestronglyMeasurable
    hq.ne' (ENNReal.div_ne_top ENNReal.ofReal_ne_top two_ne_zero)).mp ?_
  obtain ⟨_,hl,hl'⟩ := time_margin p h₂ h₃
  have hd : (Module.finrank ℝ ℝ : ℝ) < timeDecay p h₂ h₃ * p / 2 := by
    simpa only [Module.finrank_self, Nat.cast_one] using hl'.trans_le hl
  apply (integrable_one_add_norm (μ := volume) hd).congr
  filter_upwards with t
  rw [Real.norm_of_nonneg (timeKernel_pos p h₂ h₃ t).le, timeKernel, Real.norm_eq_abs,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofNat,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem timeKernel_endpoint :
    Integrable (timeKernel 2 le_rfl (by norm_num)) volume := by
  have h := timeKernel_memLp 2 le_rfl (by norm_num)
  rw [ENNReal.ofReal_ofNat, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top] at h
  exact memLp_one_iff_integrable.mp h

end Strauss.Ten
