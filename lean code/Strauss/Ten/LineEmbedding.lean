module

public import Strauss.Ten.RealDense
public import Strauss.Ten.Vendor.TauCompat.Analysis.SpecialFunctions.JapaneseBracket.Lp
public import Strauss.Ten.Vendor.FunctionSpaces.Rd.Sobolev.RellichCompactness

/-! The one-dimensional Hˢ to L∞ estimate by Fourier inversion and Cauchy–Schwarz. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s : ℝ} {f : FourierL2 ℝ} {w : ℝ → ℝ}

def lineEmbeddingConst (s : ℝ) : ℝ :=
  (eLpNorm (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 volume).toReal

theorem lineEmbeddingConst_nonneg (s : ℝ) : 0 ≤ lineEmbeddingConst s :=
  ENNReal.toReal_nonneg

theorem line_bracket_memLp (hs : 1/2 < s) :
    MemLp (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 volume := by
  apply TauCeti.memLp_rpow_neg_one_add_norm_sq
  rw [Module.finrank_self, Nat.cast_one]
  linarith

theorem lineEmbeddingConst_eq (hs : 1/2 < s) :
    lineEmbeddingConst s = √(∫ ξ : ℝ, (1 + ‖ξ‖^2)^(-s)) := by
  have h := line_bracket_memLp hs
  rw [lineEmbeddingConst, ← Lp.norm_toLp _ h, ← Real.sqrt_sq (norm_nonneg _),
    Lp.norm_sq_eq_integral_norm_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with ξ hξ
  rw [hξ, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖ξ‖^2)^(-s/2)),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + ‖ξ‖^2), Nat.cast_ofNat]
  ring_nf

theorem line_fourier_L1 (hs : 1/2 < s) (hf : MemHs s f) :
    Integrable (⇑(𝓕 f : FourierL2 ℝ)) ∧
      (∫ η, ‖(𝓕 f : FourierL2 ℝ) η‖) ≤ lineEmbeddingConst s * hsNorm s f := by
  have hs₀ : 0 ≤ s := by linarith
  have ha := unscaled_memLp hs₀ hf
  have hb := TauCeti.eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
    volume s (⇑(𝓕 f : FourierL2 ℝ))
  have he : (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (s / 2) • (𝓕 f : FourierL2 ℝ) x) =
      fun x ↦ (Rd.besselWeight s x : ℂ) * (𝓕 f : FourierL2 ℝ) x :=
    funext fun x ↦ Complex.real_smul
  rw [he] at hb
  have hm := (line_bracket_memLp hs).eLpNorm_lt_top
  have ht := ENNReal.mul_lt_top hm ha.eLpNorm_lt_top
  have hu : AEStronglyMeasurable (⇑(𝓕 f : FourierL2 ℝ)) volume :=
    Lp.aestronglyMeasurable _
  refine ⟨memLp_one_iff_integrable.mp (memLp_iff.mpr (hb.trans_lt ht)), ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hu, ← eLpNorm_one_eq_lintegral_eNorm hu,
    lineEmbeddingConst, hsNorm_eq hf]
  refine (ENNReal.toReal_mono ht.ne hb).trans ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_toLp _ ha]
  refine mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) ENNReal.toReal_nonneg
  filter_upwards [ha.coeFn_toLp, hsLift_ae hf] with η hη h'
  rw [hη, h', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Rd.besselWeight_nonneg _ _), Real.norm_of_nonneg (weight_pos _ _).le]
  exact mul_le_mul_of_nonneg_right (weight_comparison hs₀ η).1 (norm_nonneg _)

theorem line_ae_bound (hs : 1/2 < s) (hf : MemHs s f) :
    ∀ᵐ x ∂volume, ‖f x‖ ≤ lineEmbeddingConst s * hsNorm s f := by
  obtain ⟨hi,h⟩ := line_fourier_L1 hs hf
  have he := Rd.fourierInv_Lp_ae_eq_of_integrable (𝓕 f) hi
  rw [fourierInv_fourier_eq] at he
  filter_upwards [he] with x hx
  rw [hx]
  exact (Rd.norm_fourierInv_le_integral_norm _ x).trans h

theorem line_embedding (hs : 1/2 < s) (hw : MemLp w 2 volume) (hf : MemHs s (complexL2 hw)) :
    MemLp w ⊤ volume ∧ lineMax w ≤ lineEmbeddingConst s * hsNorm s (complexL2 hw) := by
  have h : ∀ᵐ x ∂volume, ‖w x‖ ≤ lineEmbeddingConst s * hsNorm s (complexL2 hw) := by
    filter_upwards [line_ae_bound hs hf, complexL2_ae hw] with x h₁ h₂
    rwa [h₂, Complex.norm_real] at h₁
  have hm := memLp_top_of_bound hw.aestronglyMeasurable _ h
  refine ⟨hm, ?_⟩
  rw [lineMax, ← Lp.norm_toLp _ hm]
  refine Lp.norm_top_le_of_ae_bound
    (mul_nonneg (lineEmbeddingConst_nonneg _) (hsNorm_nonneg _ _)) ?_
  filter_upwards [h, hm.coeFn_toLp] with x hx he
  rwa [he]

end Strauss.Ten
