module

public import Strauss.Weak.TestDerivatives
import PDE.DistributionTheory.TestFunction.IntegrationByParts

/-! The spatial integral of □h at fixed time. Equation (idea), used in Sections 3.4 and 6. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ}

theorem test_slice (u : SpacetimeTest n) (t : ℝ) :
    Continuous (fun x => u (t,x)) ∧ HasCompactSupport (fun x => u (t,x)) :=
  ⟨u.continuous.comp (continuous_const.prodMk continuous_id),
    HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (show IsCompact (tsupport u) from u.hasCompactSupport) continuous_snd)
      (fun x hx => ⟨(t,x), subset_tsupport u hx, rfl⟩)⟩

theorem test_integrable (u : SpacetimeTest n) (t : ℝ) : Integrable (fun x => u (t,x)) :=
  (test_slice u t).1.integrable_of_hasCompactSupport (test_slice u t).2

/-- Use the spatial integration-by-parts lemma on the section, with the
product-space derivative used in the weak formulation. -/
theorem integral_dx (u : SpacetimeTest n) (i : Fin n) (t : ℝ) :
    (∫ x : Space n, dx i u (t,x)) = 0 := by
  have hc : ContDiff ℝ 1 (fun x : Space n => u (t,x)) :=
    (u.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  simp_rw [dx_apply]
  exact PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport
    i hc (test_slice u t).2

theorem integral_laplacian (u : SpacetimeTest n) (t : ℝ) :
    (∫ x : Space n, ∑ i : Fin n, dx i (dx i u) (t,x)) = 0 := by
  rw [integral_finsetSum _ (fun i _ => test_integrable (dx i (dx i u)) t)]
  exact Finset.sum_eq_zero fun i _ => integral_dx (dx i u) i t

theorem integral_wave (u : SpacetimeTest n) (t : ℝ) :
    (∫ x : Space n, wave u (t,x)) = ∫ x, dt (dt u) (t,x) := by
  simp only [wave, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [integral_sub (test_integrable _ t)
    (integrable_finsetSum _ (fun i _ => test_integrable (dx i (dx i u)) t)),
    integral_laplacian, sub_zero]

theorem integral_wave_le (u : SpacetimeTest n) (t : ℝ) :
    (∫ x : Space n, wave u (t,x)) ≤ ∫ x, |dt (dt u) (t,x)| :=
  (integral_wave u t).trans_le ((le_abs_self _).trans abs_integral_le_integral_abs)

end Strauss.High.Grid
end
