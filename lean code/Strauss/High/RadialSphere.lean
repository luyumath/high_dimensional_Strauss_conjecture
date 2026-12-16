module

public import Strauss.High.RadialDecay
public import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular integration of the radial estimates in Section 2.2. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped RealInnerProductSpace
variable {n k : ℕ} {A N t R D : ℝ} {x : Space n}
variable {a b : sphere (0 : Space n) 1 → ℝ → ℂ}


def RayBounds (k : ℕ) (A : ℝ) (a : sphere (0 : Space n) 1 → ℝ → ℂ) : Prop :=
  ∀ y, ContDiff ℝ ∞ (a y) ∧ tsupport (a y) ⊆ Icc (1/2) 2 ∧
    ∀ j ≤ k, ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j (a y) ρ‖ ≤ A

theorem radial_sphere_le (hN : 0 ≤ N) (ha : RayBounds k A a)
    {z : sphere (0 : Space n) 1 → ℝ} (hz : Continuous z) :
    ‖∫ y, radialIntegral (N*z y) (a y) ∂(volume : Measure (Space n)).toSphere‖ ≤
      (2:ℝ)^k * (3/2 * A) *
        ∫ y, (1+N*|z y|)^(-(k:ℝ)) ∂(volume : Measure (Space n)).toSphere := by
  have hc : Continuous (fun y => 1+N*|z y|) :=
    continuous_const.add (continuous_const.mul hz.abs)
  have hf : Continuous (fun y => (1+N*|z y|)^(-(k:ℝ))) :=
    hc.rpow_const (fun _ => Or.inl (by positivity))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.integrable_toSphere.const_mul _)
  exact ae_of_all _ fun y =>
    radialIntegral_le hN (ha y).1 (ha y).2.1 (ha y).2.2 (z y)

theorem rays_to_cap (hN : 0 ≤ N) (ha : RayBounds k A a) (hb : RayBounds k A b)
    (x : Space n) (t : ℝ) :
    ‖(∫ y, radialIntegral (N*(⟪x,(y : Space n)⟫+t)) (a y)
        ∂(volume : Measure (Space n)).toSphere) +
      (∫ y, radialIntegral (N*(⟪x,(y : Space n)⟫-t)) (b y)
        ∂(volume : Measure (Space n)).toSphere)‖ ≤
      2*((2:ℝ)^k * (3/2 * A)) * sphereCap k N t x := by
  have hc : Continuous (fun y : sphere (0 : Space n) 1 => ⟪x,(y : Space n)⟫) :=
    continuous_const.inner continuous_subtype_val
  have hp := radial_sphere_le hN ha (hc.add (continuous_const (y := t)))
  have hm := radial_sphere_le hN hb (hc.sub (continuous_const (y := t)))
  have he : (∫ y : sphere (0 : Space n) 1, (1+N*|⟪x,(y : Space n)⟫-t|)^(-(k:ℝ))
      ∂(volume : Measure (Space n)).toSphere) = sphereCap k N t x := by
    unfold sphereCap
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [abs_sub_comm]
  simp only [Pi.add_apply, Pi.sub_apply] at hp hm
  rw [sphereCap_plus hN] at hp
  rw [he] at hm
  apply (norm_add_le _ _).trans
  exact (add_le_add hp hm).trans_eq (by ring)

end Strauss.High.Grid
end
