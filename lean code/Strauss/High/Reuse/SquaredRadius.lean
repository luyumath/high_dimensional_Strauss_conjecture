/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/
/-
Adapted from lean-dojo/PDEAtlas, commit 5937d4df5bc85c1949eb694556b8f5225c31b8e3,
PDE/FDeriv/Euclidean/Laplacian.lean, lines 98–181. Retains only the squared-radius
identity. The derivative of 2 times a coordinate uses partialDeriv_const_smul
and partialDeriv_coord, avoiding the CAS dependency. Namespace and imports
adapted. See LICENSE.PDEAtlas and NOTICE.PDEAtlas.
-/
module

public import PDE.FDeriv.Euclidean.NormSq
public import PDE.FDeriv.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
open PDE (partialDeriv laplacian)
open Filter Topology
namespace Strauss.High.Grid
open EuclideanLaplacian

/-- Laplacian chain rule for a smooth function of the squared Euclidean norm:

`Δ(f (‖x‖²)) = 4 ‖x‖² f''(‖x‖²) + 2 n f'(‖x‖²)`.

Using the squared norm rather than the norm makes the formula valid at the
origin as well. -/
theorem laplacian_comp_norm_sq {n : ℕ} (f : ℝ → ℝ)
    (x : ℝ^n) (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) :
    laplacian (n := n) (fun y : ℝ^n ↦ f (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) +
        2 * (n : ℝ) * deriv f (‖x‖ ^ 2) := by
  let q : ℝ^n → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  have hfNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (q y) := by
    apply hq.continuous.continuousAt.eventually
    simpa only [q] using hf.eventually (by simp)
  have hdfDiff : DifferentiableAt ℝ (deriv f) (q x) := by
    have hdf : ContDiffAt ℝ 1 (deriv f) (q x) := by
      simpa only [q] using hf.derivWithin (m := 1) (by norm_num)
    exact hdf.differentiableAt_one
  have hfirst (i : Fin n) :
      (fun y : ℝ^n ↦ (∂[i] (fun z ↦ f (q z))) y) =ᶠ[𝓝 x]
        fun y ↦ 2 * y i * deriv f (q y) := by
    filter_upwards [hfNear] with y hfy
    rw [PDE.partialDeriv_comp_real i (hfy.differentiableAt (by norm_num))
      ((hq.differentiable (by norm_num)) y)]
    simp [q, partialDeriv_norm_sq]
  have hsecond (i : Fin n) :
      (∂[i] (fun y ↦ (∂[i] (fun z ↦ f (q z))) y)) x =
        2 * deriv f (q x) + 4 * x i ^ 2 * deriv (deriv f) (q x) := by
    rw [PDE.partialDeriv_congr_nhds i (hfirst i)]
    have hcoord : DifferentiableAt ℝ (fun y : ℝ^n ↦ 2 * y i) x := by
      fun_prop
    have hcomp : DifferentiableAt ℝ (fun y : ℝ^n ↦ deriv f (q y)) x :=
      hdfDiff.comp x ((hq.differentiable (by norm_num)) x)
    rw [PDE.partialDeriv_mul hcoord hcomp]
    have hderivCoord :
        (∂[i] (fun y : ℝ^n ↦ 2 * y i)) x = 2 := by
      simpa [smul_eq_mul] using PDE.partialDeriv_const_smul (n := n) (E := ℝ)
        (2 : ℝ) (i := i) (f := fun y : ℝ^n ↦ y i) (x := x)
    have hderivComp :
        (∂[i] (fun y : ℝ^n ↦ deriv f (q y))) x =
          2 * x i * deriv (deriv f) (q x) := by
      rw [PDE.partialDeriv_comp_real i hdfDiff
        ((hq.differentiable (by norm_num)) x)]
      simp [q, partialDeriv_norm_sq]
    rw [hderivCoord, hderivComp]
    ring
  unfold laplacian
  calc
    (∑ i : Fin n,
        (∂[i] (fun y ↦ (∂[i] (fun z ↦ f (q z))) y)) x) =
        ∑ i : Fin n,
          (2 * deriv f (q x) +
            4 * x i ^ 2 * deriv (deriv f) (q x)) := by
      exact Finset.sum_congr rfl fun i _ ↦ hsecond i
    _ = 2 * (n : ℝ) * deriv f (q x) +
        4 * (∑ i : Fin n, x i ^ 2) * deriv (deriv f) (q x) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsum :
          (∑ i : Fin n, 4 * x i ^ 2 * deriv (deriv f) (q x)) =
            4 * (∑ i : Fin n, x i ^ 2) * deriv (deriv f) (q x) := by
        calc
          (∑ i : Fin n, 4 * x i ^ 2 * deriv (deriv f) (q x)) =
              ∑ i : Fin n, x i ^ 2 *
                (4 * deriv (deriv f) (q x)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = (∑ i : Fin n, x i ^ 2) *
                (4 * deriv (deriv f) (q x)) := by
            rw [Finset.sum_mul]
          _ = 4 * (∑ i : Fin n, x i ^ 2) *
                deriv (deriv f) (q x) := by ring
      rw [hsum]
      ring
    _ = 4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) +
        2 * (n : ℝ) * deriv f (‖x‖ ^ 2) := by
      simp only [q]
      rw [← EuclideanSpace.real_norm_sq_eq]
      ring

end Strauss.High.Grid
