module

public import Strauss.Ten.StripBoundary

/-! Normalization and removal of zero summands in 5.A8 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

def bandNormalize (hr : r ≠ ⊤) (u : BandSimple) : BandSimple :=
  ⟨u.val.map (fun x ↦ (‖simpleLp hr u‖ : ℂ)⁻¹ * x),u.property.map (mul_zero _)⟩

theorem bandNormalize_eq (hr : r ≠ ⊤) (u : BandSimple) :
    simpleLp hr (bandNormalize hr u) = (‖simpleLp hr u‖ : ℂ)⁻¹ • simpleLp hr u := by
  apply Lp.ext
  filter_upwards [simpleLp_ae hr (bandNormalize hr u),simpleLp_ae hr u,
    Lp.coeFn_smul (‖simpleLp hr u‖ : ℂ)⁻¹ (simpleLp hr u)] with x hu hx hs
  rw [hu,hs,Pi.smul_apply,hx,smul_eq_mul]
  rfl

theorem bandNormalize_unit (hr : r ≠ ⊤) {u : BandSimple} (hu : ‖simpleLp hr u‖ ≠ 0) :
    ‖simpleLp hr (bandNormalize hr u)‖ = 1 := by
  rw [bandNormalize_eq,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hu]

theorem bandNormalize_factor (hr : r ≠ ⊤) (u : BandSimple) :
    (‖simpleLp hr u‖ : ℂ) • simpleLp hr (bandNormalize hr u) = simpleLp hr u := by
  rw [bandNormalize_eq]
  rcases eq_or_ne ‖simpleLp hr u‖ 0 with hu|hu
  · simp [norm_eq_zero.mp hu]
  · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hu) _

theorem bandNormalize_ae (hr : r ≠ ⊤) (u : BandSimple) :
    u.val =ᵐ[volume] fun x ↦ (‖simpleLp hr u‖ : ℂ) * (bandNormalize hr u).val x := by
  refine (simpleLp_ae hr u).symm.trans ?_
  conv_lhs => rw [← bandNormalize_factor hr u]
  filter_upwards [Lp.coeFn_smul (‖simpleLp hr u‖ : ℂ) (simpleLp hr (bandNormalize hr u)),
    simpleLp_ae hr (bandNormalize hr u)] with x hs hx
  rw [hs,Pi.smul_apply,hx,smul_eq_mul]

def bandActive (hr : r ≠ ⊤) (s : Finset ℤ) (u : ℤ → BandSimple) :=
  s.filter (fun j ↦ ‖simpleLp hr (u j)‖ ≠ 0)

theorem bandActive_unit (hr : r ≠ ⊤) (s : Finset ℤ) (u : ℤ → BandSimple) :
    ∀ j ∈ bandActive hr s u, ‖simpleLp hr (bandNormalize hr (u j))‖ = 1 :=
  fun _ hj ↦ bandNormalize_unit hr (Finset.mem_filter.mp hj).2

theorem bandActive_size (hr : r ≠ ⊤) (s : Finset ℤ) (u : ℤ → BandSimple) :
    bandSize (bandActive hr s u) (fun j ↦ ‖simpleLp hr (u j)‖) =
      bandSize s (simpleLp hr ∘ u) := by
  simp only [bandSize,bandActive,Real.norm_of_nonneg (norm_nonneg _),Function.comp_apply]
  refine congrArg Real.sqrt (Finset.sum_filter_of_ne fun j _ h hj ↦ h ?_)
  simp [hj]

theorem bandActive_sum (hr : r ≠ ⊤) (s : Finset ℤ) (u : ℤ → BandSimple) :
    bandSum hr (bandActive hr s u)
        (stripInputs hr (fun j ↦ ‖simpleLp hr (u j)‖) (bandNormalize hr ∘ u)) =
      bandSum hr s (simpleLp hr ∘ u) := by
  simp only [bandSum,bandActive,stripInputs,Function.comp_apply,bandNormalize_factor]
  refine Finset.sum_filter_of_ne fun j _ h hj ↦ h ?_
  simp [norm_eq_zero.mp hj]

end Strauss.Ten
