module

public import Strauss.Free.Density
public import Strauss.Free.Vendor.PDE.Analysis.Calculus.EuclideanBall
public import Strauss.Free.Vendor.PDE.Analysis.Calculus.MovingBall

/-! Radial flux and the moving boundary in Lemma 2.A1 (2). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis Metric

namespace Strauss.Free
variable {n : ℕ}

/-- The radial derivative, with the zero direction used at the origin. -/
def radial (u : 𝓢(Space n, ℝ)) (x : Space n) : ℝ :=
  fderiv ℝ (⇑u) x (NormedSpace.normalize x)

theorem radial_eq_sum (u : 𝓢(Space n, ℝ)) (x : Space n) :
    radial u x = ∑ i, coord i u x * NormedSpace.normalize x i := by
  have he (y : Space n) : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
  conv_lhs => rw [radial, he (NormedSpace.normalize x), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, coord_apply]
  rfl

theorem radial_sq_le (u : 𝓢(Space n, ℝ)) (x : Space n) :
    radial u x ^ 2 ≤ ∑ i, coord i u x ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp only [radial, NormedSpace.normalize_zero_eq_zero, map_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn : ∑ i, (NormedSpace.normalize x i) ^ 2 = 1 := by
    have he := EuclideanSpace.norm_sq_eq (NormedSpace.normalize x)
    rw [NormedSpace.norm_normalize hx, one_pow] at he
    simpa only [Real.norm_eq_abs, sq_abs] using he.symm
  rw [radial_eq_sum]
  simpa only [hn, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ coord i u x) (fun i ↦ NormedSpace.normalize x i)

def boundary (u w : 𝓢(Space n, ℝ)) (x : Space n) : ℝ :=
  density u w x + w x * radial u x

theorem boundary_square (u w : 𝓢(Space n, ℝ)) (x : Space n) :
    boundary u w x = 1 / 2 * ((w x + radial u x) ^ 2 +
      (∑ i, coord i u x ^ 2) - radial u x ^ 2) := by
  unfold boundary density
  ring

theorem boundary_nonneg (u w : 𝓢(Space n, ℝ)) (x : Space n) :
    0 ≤ boundary u w x := by
  rw [boundary_square]
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((radial_sq_le u x).trans (le_add_of_nonneg_left (sq_nonneg _))))

theorem gauss [Fact (0 < n)] (u w : 𝓢(Space n, ℝ)) {r : ℝ} (hr : 0 < r) :
    ballIntegral n (fluxDiv u w) 0 r =
      sphereIntegral n (fun x ↦ w x * radial u x) 0 r := by
  unfold fluxDiv
  rw [ballIntegral_divergence_eq_sphereIntegral_normal_flux
    (flux u w) (contDiff_flux u w) 0 hr]
  congr 1
  funext x
  simp only [sub_zero, radial_eq_sum, Finset.mul_sum, flux, mul_assoc]

theorem continuous_density (u w : 𝓢(Space n, ℝ)) : Continuous (density u w) := by
  unfold density
  fun_prop

theorem sphereIntegral_boundary (u w : 𝓢(Space n, ℝ)) {r : ℝ} (hr : 0 < r) :
    sphereIntegral n (boundary u w) 0 r =
      sphereIntegral n (density u w) 0 r +
      sphereIntegral n (fun x ↦ w x * radial u x) 0 r := by
  refine sphereIntegral_add (density u w) (fun x ↦ w x * radial u x) 0 r ?_ ?_
  · exact ((continuous_density u w).comp
      (continuous_const.add (continuous_subtype_val.const_smul r))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · have he (θ : sphere (0 : Space n) 1) : NormedSpace.normalize (r • (θ : Space n)) = θ := by
      rw [NormedSpace.normalize_smul_of_pos hr,
        NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp θ.property)]
    simp only [zero_add, radial_eq_sum, he]
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

theorem hasDerivAt_interior [Fact (0 < n)] (h k : 𝓢(Space n, ℝ)) (R t : ℝ)
    (hr : 0 < R + t) :
    HasDerivAt (fun s ↦ ballIntegral n (energy h k s) 0 (R + s))
      (sphereIntegral n (boundary (realWave t h k) (realWave t k (Δ h))) 0 (R + t)) t := by
  have hr' : HasDerivAt (fun s : ℝ ↦ R + s) 1 t := (hasDerivAt_id' t).const_add R
  apply (hasDerivAt_ballIntegral_moving (energy h k) ((contDiff_energy h k).of_le (by simp))
    0 (fun s ↦ R + s) hr' hr).congr_deriv
  simp_rw [fderiv_energy_time, one_mul]
  rw [gauss _ _ hr, sphereIntegral_boundary _ _ hr, add_comm]
  rfl

end Strauss.Free
