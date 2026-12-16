module

public import Strauss.Ten.CutCompact

/-! Division of the high-frequency symbol by the fourth power of the normalized angular frequency. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- Reference annulus, centered at level 1. The quotient is identically zero near the origin. -/
def annulusQuotient (η : Space n) : ℝ := piece 1 η / (‖xi η‖ / 2) ^ 4

theorem annulusQuotient_zero {η : Space n} (h : ‖xi η‖ ≤ 1) :
    annulusQuotient η = 0 := by
  rw [annulusQuotient, piece_zero_low (by simpa using h), zero_div]

theorem annulusQuotient_smooth : ContDiff ℝ ∞ (annulusQuotient (n := n)) := by
  refine contDiff_iff_contDiffAt.mpr fun η ↦ ?_
  by_cases h : xi η = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {ζ : Space n | ‖xi ζ‖ < 1} := isOpen_lt continuous_norm_xi continuous_const
    filter_upwards [ho.mem_nhds (show ‖xi η‖ < 1 by simp [h])] with ζ hζ
    exact annulusQuotient_zero (le_of_lt hζ)
  have hd : ContDiffAt ℝ ∞ (xi (n := n)) η := by unfold xi; fun_prop
  have ha : ContDiffAt ℝ ∞ (fun ζ : Space n ↦ ‖xi ζ‖ / 2) η :=
    (hd.norm ℝ h).div contDiffAt_const two_ne_zero
  exact (contDiff_piece 1).contDiffAt.div (ha.pow 4)
    (pow_ne_zero _ (div_ne_zero (norm_ne_zero_iff.mpr h) two_ne_zero))

theorem annulusQuotient_compact : HasCompactSupport (annulusQuotient (n := n)) := by
  simp only [show (annulusQuotient (n := n)) =
      piece 1 * (fun η ↦ ((‖xi η‖ / 2) ^ 4)⁻¹) from funext fun η ↦ div_eq_mul_inv _ _]
  exact (compact_piece 1).mul_right

def annulusSymbol : 𝓢(Space n, ℂ) :=
  (annulusQuotient_compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp annulusQuotient_smooth)

theorem annulusSymbol_apply (η : Space n) : annulusSymbol η = (annulusQuotient η : ℂ) := rfl

/-- Kernel used at level j+1. No rescaling is made at level 1. -/
def annulusKernel (j : ℕ) : 𝓢(Space n, ℂ) :=
  Rd.schwartzDilate ((2:ℝ)^j) (by positivity) (𝓕⁻ annulusSymbol)

theorem annulusKernel_L1 (j : ℕ) :
    eLpNorm (⇑(annulusKernel (n := n) j)) 1 volume =
      eLpNorm (⇑(𝓕⁻ annulusSymbol : 𝓢(Space n, ℂ))) 1 volume := by
  rw [annulusKernel, Rd.coe_schwartzDilate]
  exact Rd.eLpNorm_dilate_one (SchwartzMap.integrable _) (by positivity)

theorem piece_one_scaled (j : ℕ) (η : Space n) :
    piece 1 (((2:ℝ)^j)⁻¹ • η) = piece (j+1) η := by
  rw [piece_succ 0, piece_succ]
  simp only [xi, smul_comm (2 * Real.pi), Nat.zero_add, pow_zero, pow_one, inv_one, one_smul,
    pow_succ (2:ℝ) j, mul_inv_rev, mul_smul]

theorem fourier_annulusKernel (j : ℕ) (η : Space n) :
    (𝓕 (annulusKernel j) : 𝓢(Space n, ℂ)) η =
      (↑(piece (j+1) η / (‖xi η‖ / (2:ℝ)^(j+1)) ^ 4) : ℂ) := by
  rw [annulusKernel, Rd.fourier_schwartzDilate_apply (by positivity),
    fourier_fourierInv_eq, annulusSymbol_apply, annulusQuotient, piece_one_scaled,
    norm_xi, norm_smul, Real.norm_of_nonneg (by positivity), norm_xi, pow_succ (2:ℝ) j]
  rw [show 2 * Real.pi * (((2:ℝ)^j)⁻¹ * ‖η‖) / 2 =
    2 * Real.pi * ‖η‖ / (2^j * 2) by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring]

end Strauss.Ten
