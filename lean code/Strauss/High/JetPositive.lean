module

public import Strauss.High.JetEstimates
public import Strauss.High.ForwardWave
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivatives of the initial correction at positive times. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {u : ℝ × Space n → ℝ} {v w : ℝ × Space n}
open scoped NNReal
variable {L : ℝ≥0}

theorem forwardD_interior (u : ℝ × Space n → ℝ) (hz : 0 < z.1) (v : ℝ × Space n) :
    forwardD v u z = fderiv ℝ u z v := by
  have h : forwardDomain n ∈ 𝓝 z := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with q hq
    exact le_of_lt hq
  rw [forwardD, fderivWithin_of_mem_nhds h]

theorem jetAdjust_interior (hG : Continuous G) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (jetAdjust G) z :=
  (((contDiffAt_fst.pow 2).div_const 2).mul
    (jetCut_smooth.contDiffAt.comp z contDiffAt_fst)).mul (jetAverage_smooth hG hz)

theorem jetAdjust_interiorD (hG : Continuous G) (hz : 0 < z.1) (v : ℝ × Space n) :
    ContDiffAt ℝ ∞ (forwardD v (jetAdjust G)) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (jetAdjust G)) z :=
    (jetAdjust_interior hG hz).fderiv_right (by simp)
  refine (hd.clm_apply (contDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with q hq
  exact forwardD_interior _ hq v

theorem jetAdjust_germ (G : Space n → ℝ) (h : z.1 < 1) :
    jetAdjust G =ᶠ[𝓝 z] (fun q => q.1 ^ 2 * (2:ℝ)⁻¹ * jetAverage G q) := by
  filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds h)] with q hq
  simp [jetAdjust, jetCut_one (le_of_lt hq), div_eq_mul_inv]

theorem jetAdjust_first (hG : Continuous G) (hz : 0 < z.1) (ht : z.1 < 1)
    (v : ℝ × Space n) :
    forwardD v (jetAdjust G) z =
      z.1 * v.1 * jetAverage G z + z.1^2 / 2 * fderiv ℝ (jetAverage G) z v := by
  have hd := ((jetAverage_smooth hG hz).differentiableAt (by simp)).hasFDerivAt
  have ha := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).mul_const (2:ℝ)⁻¹
  rw [forwardD_interior _ hz, (jetAdjust_germ G ht).fderiv_eq]
  refine (congrArg (fun A : (ℝ × Space n) →L[ℝ] ℝ => A v) (ha.mul hd).fderiv).trans ?_
  simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.coe_fst']
  norm_num
  ring

theorem jetAdjust_second (hG : Continuous G) (hz : 0 < z.1) (ht : z.1 < 1)
    (v w : ℝ × Space n) :
    forwardD w (forwardD v (jetAdjust G)) z =
      v.1 * w.1 * jetAverage G z + z.1 * v.1 * fderiv ℝ (jetAverage G) z w +
      z.1 * w.1 * fderiv ℝ (jetAverage G) z v +
      z.1^2 / 2 * fderiv ℝ (fun a => fderiv ℝ (jetAverage G) a v) z w := by
  have he : forwardD v (jetAdjust G) =ᶠ[𝓝 z] fun q =>
      q.1 * v.1 * jetAverage G q + q.1^2 / 2 * fderiv ℝ (jetAverage G) q v := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds hz ht)] with q hq
    exact jetAdjust_first hG hq.1 hq.2 v
  have h := jetAverage_smooth hG hz
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (jetAverage G)) z := h.fderiv_right (by simp)
  have hd₂ := ((h₂.clm_apply (contDiffAt_const (c := v))).differentiableAt (by simp)).hasFDerivAt
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have ha := (hf.pow 2).mul_const (2:ℝ)⁻¹
  have hp := ((hf.mul_const v.1).mul hd).add (ha.mul hd₂)
  rw [forwardD_interior _ hz, he.fderiv_eq]
  simp only [div_eq_mul_inv]
  refine (congrArg (fun A : (ℝ × Space n) →L[ℝ] ℝ => A w) hp.fderiv).trans ?_
  simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.coe_fst']
  norm_num
  ring

end Strauss.High.Grid
end
