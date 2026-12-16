module

public import Strauss.High.SphericalCap
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflection of the positive phase on the unit sphere. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}
variable {x : Space n}

theorem surface_isometry (T : Space n ≃ₗᵢ[ℝ] Space n) {F : Space n → ℝ}
    (hc : Continuous F) :
    (∫ y : sphere (0 : Space n) 1, F (T y) ∂(volume : Measure (Space n)).toSphere) =
      ∫ y : sphere (0 : Space n) 1, F y ∂(volume : Measure (Space n)).toSphere := by
  let S := sphere (0 : Space n) 1
  have hT : ∀ z ∈ S, T z ∈ S := fun z hz => by simpa [S] using hz
  have hF : Continuous (fun y : S => F y) := hc.comp continuous_subtype_val
  have he := integral_map (μ := (volume : Measure (Space n)).toSphere)
    (T.continuous.subtype_map hT).aemeasurable hF.aestronglyMeasurable
  rw [T.map_toSphere volume, T.measurePreserving.map_eq] at he
  exact he.symm

theorem sphereCap_plus (hN : 0 ≤ N) (k t : ℝ) (x : Space n) :
    (∫ y : sphere (0 : Space n) 1, (1+N*|⟪x,(y : Space n)⟫+t|)^(-k)
      ∂(volume : Measure (Space n)).toSphere) = sphereCap k N t x := by
  let F := fun z : Space n => (1+N*|t-⟪x,z⟫|)^(-k)
  have h : Continuous F := by
    have hh : Continuous (fun z : Space n => 1+N*|t-⟪x,z⟫|) :=
      continuous_const.add (continuous_const.mul
        (continuous_const.sub (continuous_const.inner continuous_id)).abs)
    exact hh.rpow_const (fun _ => Or.inl (by positivity))
  refine Eq.trans ?_ (surface_isometry (LinearIsometryEquiv.neg ℝ) h)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (1+N*|⟪x,(y : Space n)⟫+t|)^(-k) = (1+N*|t-⟪x,-(y : Space n)⟫|)^(-k)
  rw [inner_neg_right, sub_neg_eq_add, add_comm t]

end Strauss.High.Grid
end
