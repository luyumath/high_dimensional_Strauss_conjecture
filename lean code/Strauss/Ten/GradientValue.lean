module

public import Strauss.Ten.FreeCoordinates

/-! The H^σ gradient in angular Fourier coordinates for the uniform estimate in §5.3(3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {h k g : L2 n} {F : ℝ → L2 n}

def gradRatio (η : Space n) : ℂ := (‖xi η‖ : ℂ) / (weight 1 η : ℂ)

theorem gradRatio_cancel (η : Space n) :
    gradRatio η * (weight 1 η : ℂ) = (‖xi η‖ : ℂ) :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne')

theorem gradRatio_bound (η : Space n) : ‖gradRatio η‖ ≤ 1 := by
  rw [gradRatio,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (weight_pos _ _).le]
  exact (div_le_one (weight_pos _ _)).mpr (norm_xi_le_weight_one η)

theorem gradRatio_mem : MemLp (gradRatio (n := n)) ⊤ volume := by
  have hx : Continuous (xi (n := n)) := by unfold xi; fun_prop
  have hc : Continuous (gradRatio (n := n)) :=
    (Complex.continuous_ofReal.comp hx.norm).div
      (Complex.continuous_ofReal.comp (continuous_weight _))
      (fun η ↦ Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne')
  exact memLp_top_of_bound hc.aestronglyMeasurable 1 (.of_forall gradRatio_bound)

def gradOp : L2 n →L[ℂ] L2 n := symbolOp gradRatio_mem

theorem gradOp_bound : ‖gradOp (n := n)‖ ≤ 1 := symbolOp_bound _ gradRatio_bound

theorem gradOp_ae (u : L2 n) : ⇑(gradOp u) =ᵐ[volume] fun η ↦ gradRatio η * u η :=
  symbolOp_ae _ _

def gradValue (σ : ℝ) (h : L2 n) : L2 n := gradOp (hsValue (σ+1) h)
def hsGradNorm (σ : ℝ) (h : L2 n) : ℝ := ‖gradValue σ h‖

theorem gradValue_ae (hh : MemHs (σ+1) h) :
    ⇑(gradValue σ h) =ᵐ[volume] fun η ↦ (‖xi η‖ : ℂ) * ((weight σ η : ℂ) * (𝓕 h : L2 n) η) := by
  filter_upwards [gradOp_ae (hsValue (σ+1) h),hsValue_ae hh] with η h₁ h₂
  rw [gradValue,h₁,h₂,weight_add,Complex.ofReal_mul,mul_comm (weight σ η : ℂ),
    mul_assoc (weight 1 η : ℂ),← mul_assoc,gradRatio_cancel]

theorem hsGradNorm_le (hh : MemHs (σ+1) h) : hsGradNorm σ h ≤ hsNorm (σ+1) h := by
  rw [← hsValue_norm hh]
  exact (gradOp.le_of_opNorm_le gradOp_bound _).trans_eq (one_mul _)

theorem hsGradNorm_add_le (hh : MemHs (σ+1) h) (hk : MemHs (σ+1) k) :
    hsGradNorm σ (h+k) ≤ hsGradNorm σ h + hsGradNorm σ k := by
  simp only [hsGradNorm,gradValue,hsValue_add hh hk,map_add]
  exact norm_add_le _ _

end Strauss.Ten
