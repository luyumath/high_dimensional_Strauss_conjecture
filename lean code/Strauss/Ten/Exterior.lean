module

public import Strauss.Ten.WaveReal
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Lp.IndicatorOperator

/-! The exterior indicator on spatial Lᵖ and its kernel, used in 5.A11 and in the iteration. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {R t T τ σ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {h k : L2 n} {F : ℝ → L2 n}

def InRadius (R : ℝ) (u : Space n → ℂ) : Prop :=
  ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0

theorem InRadius.congr {u v : Space n → ℂ} (hu : InRadius R u) (he : u =ᵐ[volume] v) :
    InRadius R v := by
  filter_upwards [hu,he] with x hx hy
  rw [← hy]
  exact hx

theorem measurable_exterior (R : ℝ) : MeasurableSet {x : Space n | R < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

def exterior (R : ℝ) : Lp ℂ p (volume : Measure (Space n)) →L[ℂ]
    Lp ℂ p (volume : Measure (Space n)) :=
  Rd.indicatorLp (measurable_exterior R)

theorem norm_exterior_le (R : ℝ) (u : Lp ℂ p (volume : Measure (Space n))) :
    ‖exterior R u‖ ≤ ‖u‖ :=
  Rd.norm_indicatorLp_le _ _

theorem exterior_eq_zero {u : Lp ℂ p (volume : Measure (Space n))} :
    exterior R u = 0 ↔ InRadius R (⇑u) := by
  let E : Set (Space n) := {x | R < ‖x‖}
  have he : MeasurableSet E := measurable_exterior R
  have heq := Rd.indicatorLp_eq_iff_ae_eq_restrict he (F := u) (f := 0)
  rw [map_zero] at heq
  have hz : ⇑(0 : Lp ℂ p (volume : Measure (Space n))) =ᵐ[volume.restrict E] 0 :=
    ae_restrict_of_ae (s := E) (Lp.coeFn_zero ℂ p (volume : Measure (Space n)))
  exact heq.trans <| (show (⇑u =ᵐ[volume.restrict E] ⇑(0 : Lp ℂ p (volume : Measure (Space n)))) ↔
    ⇑u =ᵐ[volume.restrict E] 0 from ⟨fun h ↦ h.trans hz,fun h ↦ h.trans hz.symm⟩).trans
      (ae_restrict_iff' he)

theorem radius_zero (R : ℝ) : InRadius R (⇑(0 : Lp ℂ p (volume : Measure (Space n)))) :=
  exterior_eq_zero.mp (map_zero _)

theorem InRadius.add {u v : Lp ℂ p (volume : Measure (Space n))}
    (hu : InRadius R (⇑u)) (hv : InRadius R (⇑v)) : InRadius R (⇑(u+v)) := by
  rw [← exterior_eq_zero,map_add,exterior_eq_zero.mpr hu,exterior_eq_zero.mpr hv,add_zero]

theorem InRadius.smul {u : Lp ℂ p (volume : Measure (Space n))}
    (hu : InRadius R (⇑u)) (c : ℂ) : InRadius R (⇑(c • u)) := by
  rw [← exterior_eq_zero,map_smul,exterior_eq_zero.mpr hu,smul_zero]

end Strauss.Ten
