module

public import Strauss.Free.Slab
public import Mathlib.Analysis.Calculus.MeanValue

/-! Polar differentiation and exterior integration by parts in Lemma 2.A1 (2). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis Metric Set

namespace Strauss.Free
variable {n : ℕ}

/-- Exterior of the **closed** ball, as in the strict support statement. -/
def exterior (h k : 𝓢(Space n, ℝ)) (R t : ℝ) : ℝ :=
  ∫ x in (closedBall (0 : Space n) (R + t))ᶜ, energy h k t x

theorem integral_exterior_eq {f : Space n → ℝ} (hf : Integrable f)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in (closedBall (0 : Space n) r)ᶜ, f x) = (∫ x, f x) - ballIntegral n f 0 r := by
  have hb : closedBall (0 : Space n) r =ᵐ[volume] ball 0 r := by
    apply ae_eq_set.mpr
    constructor
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero volume _ hr.ne'
    · rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  have he := integral_add_compl (measurableSet_closedBall (x := 0) (ε := r)) hf
  rw [setIntegral_congr_set hb] at he
  unfold ballIntegral
  linarith

theorem exterior_eq [Fact (0 < n)] (h k : 𝓢(Space n, ℝ)) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    exterior h k R t = (∫ x, energy h k 0 x) - ballIntegral n (energy h k t) 0 (R + t) := by
  unfold exterior
  rw [integral_exterior_eq (f := energy h k t) (integrable_density _ _) (add_pos_of_pos_of_nonneg hR ht),
    total_energy h k ht]

/-- The inner sphere of an exterior region is oriented toward the origin. -/
theorem exterior_divergence [Fact (0 < n)] (u w : 𝓢(Space n, ℝ)) {r : ℝ} (hr : 0 < r) :
    (∫ x in (closedBall (0 : Space n) r)ᶜ, fluxDiv u w x) =
      -sphereIntegral n (fun x ↦ w x * radial u x) 0 r := by
  rw [integral_exterior_eq (integrable_fluxDiv u w) hr, integral_fluxDiv,
    zero_sub, gauss u w hr]

/-- First differentiate the radial lower limit, before substituting the boundary flux. -/
theorem hasDerivWithinAt_exterior_raw [Fact (0 < n)] (h k : 𝓢(Space n, ℝ))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    HasDerivWithinAt (exterior h k R)
      ((∫ x in (closedBall (0 : Space n) (R + t))ᶜ,
        fluxDiv (realWave t h k) (realWave t k (Δ h)) x) -
        sphereIntegral n (energy h k t) 0 (R + t)) Strauss.time t := by
  have hr := add_pos_of_pos_of_nonneg hR ht
  have hr' : HasDerivAt (fun s : ℝ ↦ R + s) 1 t := (hasDerivAt_id' t).const_add R
  have hd := (hasDerivAt_ballIntegral_moving (energy h k) ((contDiff_energy h k).of_le (by simp))
    0 (fun s ↦ R + s) hr' hr).const_sub (∫ x, energy h k 0 x)
  refine (hd.hasDerivWithinAt.congr (fun _ hs ↦ exterior_eq h k hR hs)
    (exterior_eq h k hR ht)).congr_deriv ?_
  simp_rw [fderiv_energy_time]
  rw [integral_exterior_eq (integrable_fluxDiv _ _) hr, integral_fluxDiv]
  ring

theorem hasDerivWithinAt_exterior [Fact (0 < n)] (h k : 𝓢(Space n, ℝ))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    HasDerivWithinAt (exterior h k R)
      (-sphereIntegral n (boundary (realWave t h k) (realWave t k (Δ h))) 0 (R + t))
      Strauss.time t := by
  have hr := add_pos_of_pos_of_nonneg hR ht
  apply (hasDerivWithinAt_exterior_raw h k hR ht).congr_deriv
  rw [exterior_divergence _ _ hr, sphereIntegral_boundary _ _ hr, energy]
  ring

theorem exterior_nonneg (h k : 𝓢(Space n, ℝ)) (R t : ℝ) : 0 ≤ exterior h k R t :=
  setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦ density_nonneg _ _ _

theorem exterior_antitone [Fact (0 < n)] (h k : 𝓢(Space n, ℝ)) {R : ℝ} (hR : 0 < R) :
    AntitoneOn (exterior h k R) Strauss.time := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ -sphereIntegral n
      (boundary (realWave t h k) (realWave t k (Δ h))) 0 (R + t))
  · exact fun t ht ↦ (hasDerivWithinAt_exterior h k hR ht).continuousWithinAt
  · exact fun t ht ↦ (hasDerivWithinAt_exterior h k hR (interior_subset ht)).mono interior_subset
  · exact fun t _ ↦ neg_nonpos.mpr (sphereIntegral_nonneg fun _ _ ↦ boundary_nonneg _ _ _)

/-- The completed square in the second line of the boundary identity. -/
theorem exterior_balance [Fact (0 < n)] (h k : 𝓢(Space n, ℝ)) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    let u := realWave t h k
    let w := realWave t k (Δ h)
    derivWithin (exterior h k R) Strauss.time t =
      -(1 / 2) * sphereIntegral n (fun x ↦ (w x + radial u x) ^ 2 +
        (∑ i, coord i u x ^ 2) - radial u x ^ 2) 0 (R + t) ∧
    derivWithin (exterior h k R) Strauss.time t ≤ 0 := by
  let u := realWave t h k
  let w := realWave t k (Δ h)
  have hd := (hasDerivWithinAt_exterior h k hR ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have he : boundary u w = fun x ↦ 1 / 2 * ((w x + radial u x) ^ 2 +
      (∑ i, coord i u x ^ 2) - radial u x ^ 2) := funext (boundary_square u w)
  dsimp only
  rw [hd]
  refine ⟨?_, neg_nonpos.mpr (sphereIntegral_nonneg fun _ _ ↦ boundary_nonneg _ _ _)⟩
  change -sphereIntegral n (boundary u w) 0 (R + t) = _
  rw [he, sphereIntegral_const_mul, neg_mul]

end Strauss.Free
