module

public import Strauss.Ten.CosPrimitive
public import Strauss.Ten.Triangle

/-! Fubini on 0 ≤ τ ≤ r ≤ t, using only the strong continuity of the cosine family. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}
variable {F : ℝ → L2 n}

theorem interval_eq_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (h : a ≤ b) :
    (∫ r in a..b, f r) = ∫ r, f r ∂closedTime a b := by
  rw [intervalIntegral.integral_of_le h,closedTime,integral_Icc_eq_integral_Ioc]

theorem triangle_column (F : ℝ → L2 n) (hτ : τ ∈ Icc 0 t) :
    (∫ r, delayed cosOp F r τ ∂closedTime 0 t) = sinOp (t-τ) (F τ) := by
  have he : (fun r ↦ delayed cosOp F r τ) =
      (Ici τ).indicator (fun r ↦ cosOp (r-τ) (F τ)) := by
    funext r
    simp only [delayed,indicator_apply,mem_Ici]
  have hi : Ici τ ∩ Icc 0 t = Icc τ t :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hτ.1.trans h.1,h.2⟩⟩
  rw [he,integral_indicator measurableSet_Ici,closedTime,
    Measure.restrict_restrict measurableSet_Ici,hi,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hτ.2,
    intervalIntegral.integral_comp_sub_right (fun r ↦ cosOp r (F τ)),sub_self,integral_cosOp]

theorem triangle_fubini (ht : 0 ≤ t) (hF : Integrable F (closedTime 0 t)) :
    opIntegral sinOp F t = ∫ r in (0:ℝ)..t, opIntegral cosOp F r := by
  let _ := closedTime_finite 0 t
  rw [opIntegral,interval_eq_closed _ ht,interval_eq_closed _ ht]
  calc
    _ = ∫ τ, ∫ r, delayed cosOp F r τ ∂closedTime 0 t ∂closedTime 0 t :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc
        fun _ hτ ↦ (triangle_column F hτ).symm)
    _ = ∫ r, ∫ τ, delayed cosOp F r τ ∂closedTime 0 t ∂closedTime 0 t :=
      (integral_integral_swap (f := delayed cosOp F) (triangle_integrable hF)).symm
    _ = _ := integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun _ hr ↦ (opIntegral_fixed cosOp F hr).symm)

theorem duhamel_velocity_primitive (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    hsValue σ (duhamel F t) =
      ∫ r in (0:ℝ)..t, hsValue σ (duhamelVelocity F r) := by
  rw [(duhamel_hs hσ hF ht).2,
    triangle_fubini ht.1 (hF.2.mono_measure (closedTime_mono le_rfl ht.2))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun _ hr ↦ (duhamelVelocity_hs hσ hF ⟨hr.1,hr.2.trans ht.2⟩).2.symm

end Strauss.Ten
