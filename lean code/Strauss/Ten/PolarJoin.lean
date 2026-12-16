module

public import Strauss.Ten.Line
public import Strauss.Free.Vendor.PDE.Analysis.Integration.Polar
public import Strauss.Ten.Vendor.TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-! Polar coordinates in the nine directions orthogonal to the distinguished axis. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Metric PDE.Analysis
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- Rotate the first coordinate to the polar axis, without dividing by its length. -/
theorem polar_axis (v : Space 10) : ∃ e : Space 10 ≃ₗᵢ[ℝ] Space 10,
    ∀ y, ⟪v,y⟫ = ‖v‖ * e y 0 := by
  have h (d : ℕ) (hd : Module.finrank ℝ (Space 10) = d) (i : Fin d) :
      ∃ e : Space 10 ≃ₗᵢ[ℝ] Space d, ∀ y, ⟪v,y⟫ = ‖v‖ * e y i := by
    subst d
    exact TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i
  exact h 10 finrank_euclideanSpace_fin 0

def polarJoin : ℝ × Space 9 ≃ᵐ Space 10 :=
  (lineCoord.symm.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl (Space 9))).trans
    (euclideanSumMeasurableEquiv 1 9).symm

theorem polarJoin_first (t : ℝ) (y : Space 9) : polarJoin (t,y) 0 = t := by
  have h := congrArg Prod.fst ((euclideanSumMeasurableEquiv 1 9).apply_symm_apply
    (lineCoord.symm t,y))
  exact (congrArg (fun x : Space 1 ↦ x 0) h).trans (OrthonormalBasis.singleton_repr t (0 : Fin 1))

theorem polarJoin_sq (t : ℝ) (y : Space 9) : ‖polarJoin (t,y)‖^2 = t^2 + ‖y‖^2 := by
  change ‖(euclideanSumLinearIsometry 1 9).symm (WithLp.toLp 2 (lineCoord.symm t,y))‖ ^ 2 = _
  rw [(euclideanSumLinearIsometry 1 9).symm.norm_map, WithLp.prod_norm_eq_add (by norm_num)]
  simpa [lineCoord.symm.norm_map, Real.norm_eq_abs, sq_abs] using
    (Real.rpow_inv_natCast_pow (n := 2) (add_nonneg (sq_nonneg t) (sq_nonneg ‖y‖)) two_ne_zero)

theorem polarJoin_measurePreserving :
    MeasurePreserving polarJoin (volume.prod volume) volume := by
  exact ((euclideanSumMeasurableEquiv_measurePreserving 1 9).symm _).comp
    (lineCoord.symm.measurePreserving.prod (MeasurePreserving.id (volume : Measure (Space 9))))

abbrev Directions (n : ℕ) := sphere (0 : Space n) 1
abbrev surface (n : ℕ) : Measure (Directions n) := (volume : Measure (Space n)).toSphere

theorem polarJoin_norm (t r : ℝ) (ω : Directions 9) :
    ‖polarJoin (t,r • (ω : Space 9))‖ = √(t^2 + r^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), polarJoin_sq, norm_smul,
    mem_sphere_zero_iff_norm.mp ω.property,mul_one,Real.norm_eq_abs,sq_abs]

theorem integral_polarJoin {g : Space 10 → ℝ} (hg : Integrable g volume) :
    (∫ y, g y) = ∫ t : ℝ, ∫ r in Ioi (0:ℝ), r^8 *
      ∫ ω : Directions 9, g (polarJoin (t,r • (ω : Space 9))) ∂surface 9 := by
  have hp := polarJoin_measurePreserving.integrable_comp_of_integrable hg
  rw [← polarJoin_measurePreserving.integral_comp polarJoin.measurableEmbedding g,
    integral_prod (fun x ↦ g (polarJoin x)) hp]
  refine integral_congr_ae ?_
  filter_upwards [hp.prod_right_ae] with t ht
  simpa only [Function.comp_apply,finrank_euclideanSpace_fin,show 9-1 = (8:ℕ) by decide,
    smul_eq_mul] using integral_polar_addHaar_iterated volume _ ht

end Strauss.Ten
