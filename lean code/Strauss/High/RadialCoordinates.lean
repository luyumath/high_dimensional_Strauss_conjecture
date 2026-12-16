/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/
/-
Adapted from lean-dojo/PDEAtlas, 5937d4df5bc85c1949eb694556b8f5225c31b8e3.
PDE/FDeriv/Euclidean/Norm.lean, PDE/FDeriv/Euclidean/Laplacian.lean (65–76, 183–303)
and PDE/CoordinateSystems/Radial.lean (50–51). Only the radial identities are
retained. Local imports and namespace, radial Laplacian expanded in the statement.
See Reuse/LICENSE.PDEAtlas and Reuse/NOTICE.PDEAtlas.
-/
module

public import Strauss.High.Reuse.SquaredRadius
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open PDE (partialDeriv laplacian)
open Filter Topology

namespace Strauss.High.Grid
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from the origin, the norm has derivative
`h ↦ ⟨‖x‖⁻¹ x, h⟩ℝ`. -/
theorem hasFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt norm (innerSL ℝ ((‖x‖)⁻¹ • x)) x := by
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hxnormSq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxnorm
  have hnormSq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    simpa using (Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x))
  have hsqrt : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x :=
    hnormSq.sqrt hxnormSq
  have hmap : (1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x) =
      innerSL ℝ ((‖x‖)⁻¹ • x) := by
    calc
      (1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x) =
          (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) := by
        simp [Real.sqrt_sq (norm_nonneg x)]
      _ = ((1 / (2 * ‖x‖)) * 2) • innerSL ℝ x := by
        simp [smul_smul]
      _ = (1 / ‖x‖) • innerSL ℝ x := by
        congr 1
        field_simp [hxnorm]
      _ = innerSL ℝ ((‖x‖)⁻¹ • x) := by
        ext y
        simp [div_eq_inv_mul, mul_comm]
  simpa [pow_two] using hsqrt.congr_fderiv hmap

/-- Away from the origin, `fderiv ℝ norm x = innerSL ℝ (‖x‖⁻¹ • x)`. -/
theorem fderiv_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    fderiv ℝ norm x = innerSL ℝ ((‖x‖)⁻¹ • x) :=
  (hasFDerivAt_norm_of_ne_zero hx).fderiv


end

/-- The `i`th coordinate derivative of the Euclidean norm is `x i / ‖x‖`. At the origin both
sides are `0`: the norm is not differentiable there because `i` makes `ℝ^n` nontrivial. -/
theorem partialDeriv_norm {n : ℕ} (i : Fin n) {x : ℝ^n} :
    (∂[i] (norm : ℝ^n → ℝ)) x = x i / ‖x‖ := by
  unfold partialDeriv
  rcases eq_or_ne x 0 with rfl | hx
  · have : Nontrivial (ℝ^n) := ⟨⟨EuclideanSpace.single i 1, 0, by simp⟩⟩
    rw [fderiv_zero_of_not_differentiableAt (not_differentiableAt_norm_zero _)]
    simp
  rw [fderiv_norm_of_ne_zero hx]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right,
    div_eq_mul_inv, mul_comm]

/-- Radial Laplacian formula:
`Δ(f (‖x‖)) = f''(‖x‖) + (n - 1) / ‖x‖ * f'(‖x‖)`. -/
theorem laplacian_radial {n : ℕ} (f : ℝ → ℝ)
    (x : ℝ^n) (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f ‖x‖) :
    laplacian (f ∘ norm) x =
      deriv (deriv f) ‖x‖ + ((n : ℝ) - 1) / ‖x‖ * deriv f ‖x‖ := by
  let r := ‖x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.2 hx
  have h_diff_f_nhds : ∀ᶠ r' in nhds r, DifferentiableAt ℝ f r' := by
    obtain ⟨U, hU_nhds, h_diff_on⟩ :=
      ContDiffAt.contDiffOn hf (le_refl (2 : WithTop ℕ∞)) (fun h ↦ by cases h)
    obtain ⟨V, hV_props⟩ := (nhds_basis_opens r).mem_iff.mp hU_nhds
    rcases hV_props with ⟨⟨hrV, hV_open⟩, hVU⟩
    filter_upwards [hV_open.mem_nhds hrV] with r' hr'
    apply DifferentiableOn.differentiableAt
      ((h_diff_on.mono hVU).differentiableOn (by norm_num))
    exact hV_open.mem_nhds hr'
  have h_partial_eq_nhds (i : Fin n) :
      ∀ᶠ y in nhds x,
        (∂[i] (f ∘ (norm : ℝ^n → ℝ))) y =
          deriv f ‖y‖ * (y i / ‖y‖) := by
    filter_upwards [continuous_norm.continuousAt.eventually h_diff_f_nhds,
      eventually_ne_nhds hx] with y h_diff_y hy_ne
    change (∂[i] (fun z : ℝ^n ↦ f ‖z‖)) y = _
    rw [PDE.partialDeriv_comp_real i h_diff_y
      (differentiableAt_id.norm ℝ hy_ne)]
    rw [partialDeriv_norm i]
    ring
  unfold laplacian
  have h_sum :
      ∑ i, (∂[i] (fun y ↦ (∂[i] (f ∘ (norm : ℝ^n → ℝ))) y)) x =
        ∑ i, (deriv f r / r - deriv f r * x i ^ 2 / r ^ 3 +
          deriv (deriv f) r * x i ^ 2 / r ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [PDE.partialDeriv_congr_nhds i (h_partial_eq_nhds i)]
    let u := fun y : ℝ^n ↦ deriv f ‖y‖
    let v := fun y : ℝ^n ↦ y i / ‖y‖
    have h_diff_deriv_f : DifferentiableAt ℝ (deriv f) r := by
      have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) r := by
        simpa using (hf.fderiv_right (m := 1) (n := 2) (by norm_num))
      have hconst : ContDiffAt ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) r := by
        simpa using (contDiffAt_const :
          ContDiffAt ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) r)
      have happly : ContDiffAt ℝ 1 (fun y : ℝ ↦ (fderiv ℝ f y) 1) r :=
        hf'.clm_apply hconst
      simpa [← toSpanSingleton_deriv] using happly.differentiableAt
    have h_diff_u : DifferentiableAt ℝ u x := by
      apply DifferentiableAt.comp x h_diff_deriv_f
        (differentiableAt_id.norm ℝ hx)
    have h_diff_v : DifferentiableAt ℝ v x := by
      apply DifferentiableAt.mul
      · exact
          (EuclideanSpace.proj i :
            ℝ^n →L[ℝ] ℝ).differentiableAt
      · apply DifferentiableAt.inv
        · exact differentiableAt_id.norm ℝ hx
        · exact norm_ne_zero_iff.2 hx
    have h_du :
        (∂[i] u) x =
          deriv (deriv f) r * (x i / r) := by
      dsimp only [u]
      have h_diff_norm : DifferentiableAt ℝ (norm : ℝ^n → ℝ) x :=
        differentiableAt_id.norm ℝ hx
      rw [PDE.partialDeriv_comp_real (u := norm) i h_diff_deriv_f h_diff_norm]
      rw [partialDeriv_norm i]
      dsimp only [r]
      ring
    have h_dv :
        (∂[i] v) x = 1 / r - x i ^ 2 / r ^ 3 := by
      change (∂[i] (fun y : ℝ^n ↦ y i / ‖y‖)) x = _
      have h_diff_coord :
          DifferentiableAt ℝ
            (fun y : ℝ^n ↦ y i) x := by
        simpa using
          (EuclideanSpace.proj i :
            ℝ^n →L[ℝ] ℝ).differentiableAt
      have h_diff_norm : DifferentiableAt ℝ norm x :=
        differentiableAt_id.norm ℝ hx
      rw [PDE.partialDeriv_div i (fun y : ℝ^n ↦ y i) norm x
        h_diff_coord h_diff_norm (norm_ne_zero_iff.2 hx)]
      rw [partialDeriv_norm i]
      simp only [PDE.partialDeriv_coord, ite_eq_left, one_mul, r]
      field_simp [hr]
    change (∂[i] (fun y ↦ u y * v y)) x = _
    rw [PDE.partialDeriv_mul h_diff_u h_diff_v]
    rw [h_du, h_dv]
    dsimp [u, v]
    ring
  rw [h_sum]
  have h1 : ∑ i : Fin n, deriv f r / r = n * deriv f r / r := by
    simp
    ring
  have h_sum_sq : ∑ i, x i ^ 2 = r ^ 2 := by
    simp only [pow_two]
    have : ∑ i, x i * x i = @inner ℝ _ _ x x := rfl
    rw [this]
    rw [real_inner_self_eq_norm_sq]
    simp [r, pow_two]
  have h2 :
      ∑ i : Fin n, deriv f r * x i ^ 2 / r ^ 3 =
        deriv f r / r := by
    rw [← Finset.sum_div]
    rw [← Finset.mul_sum]
    rw [h_sum_sq]
    simp [r]
    field_simp [hr]
  have h3 :
      ∑ i : Fin n, deriv (deriv f) r * x i ^ 2 / r ^ 2 =
        deriv (deriv f) r := by
    rw [← Finset.sum_div]
    rw [← Finset.mul_sum]
    rw [h_sum_sq]
    simp [r]
    field_simp [hr]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  field_simp [hr]
  ring

end Strauss.High.Grid
end
