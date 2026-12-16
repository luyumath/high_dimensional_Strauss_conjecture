module

public import Strauss.Free.Spatial

/-! Pointwise conservation law in Lemma 2.A1 (2), in the product time-space coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Free
variable {n : ℕ}

/-- Energy density at one time, with displacement u and velocity w. -/
def density (u w : 𝓢(Space n, ℝ)) (x : Space n) : ℝ :=
  1 / 2 * (w x ^ 2 + ∑ i, coord i u x ^ 2)

def flux (u w : 𝓢(Space n, ℝ)) (i : Fin n) (x : Space n) : ℝ :=
  w x * coord i u x

def fluxDiv (u w : 𝓢(Space n, ℝ)) (x : Space n) : ℝ :=
  ∑ i, PDE.partialDeriv i (flux u w i) x

def energy (h k : 𝓢(Space n, ℝ)) (t : ℝ) : Space n → ℝ :=
  density (realWave t h k) (realWave t k (Δ h))

theorem density_nonneg (u w : 𝓢(Space n, ℝ)) (x : Space n) : 0 ≤ density u w x := by
  unfold density
  positivity

theorem density_velocity_le (u w : 𝓢(Space n, ℝ)) (x : Space n) :
    w x ^ 2 ≤ 2 * density u w x := by
  have hs : 0 ≤ ∑ i, coord i u x ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  unfold density
  linarith

theorem contDiff_flux (u w : 𝓢(Space n, ℝ)) (i : Fin n) : ContDiff ℝ 1 (flux u w i) :=
  (w.smooth 1).mul ((coord i u).smooth 1)

theorem contDiff_energy (h k : 𝓢(Space n, ℝ)) : ContDiff ℝ ∞ (Function.uncurry (energy h k)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Space n ↦
    1 / 2 * (realWave p.1 k (Δ h) p.2 ^ 2 + ∑ i, coord i (realWave p.1 h k) p.2 ^ 2))
  simp_rw [coord_realWave]
  exact contDiff_const.mul (((contDiff_realWave k (Δ h)).pow 2).add
    (ContDiff.sum fun i _ ↦ (contDiff_realWave (coord i h) (coord i k)).pow 2))

theorem fluxDiv_eq (u w : 𝓢(Space n, ℝ)) (x : Space n) :
    fluxDiv u w x = w x * Δ u x + ∑ i, coord i u x * coord i w x := by
  rw [fluxDiv, laplacian_coords, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := congrFun
    (PDE.partialDeriv_mul_of_contDiff i (w.smooth 1) ((coord i u).smooth 1)) x
  unfold flux
  rw [hd, ← coord_apply, ← coord_apply]
  ring

/-- The time derivative of the density is exactly the spatial divergence. -/
theorem hasDerivAt_energy (h k : 𝓢(Space n, ℝ)) (t : ℝ) (x : Space n) :
    HasDerivAt (fun s ↦ energy h k s x)
      (fluxDiv (realWave t h k) (realWave t k (Δ h)) x) t := by
  have hw := (hasDerivAt_velocity h k x t).fun_pow 2
  have hg := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_coord i h k x t).fun_pow 2
  apply ((hw.add hg).const_mul (1 / 2 : ℝ)).congr_deriv
  rw [fluxDiv_eq]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp_rw [mul_assoc (2 : ℝ)]
  rw [← Finset.mul_sum]
  ring

theorem fderiv_energy_time (h k : 𝓢(Space n, ℝ)) (t : ℝ) (x : Space n) :
    fderiv ℝ (Function.uncurry (energy h k)) (t, x) (1, 0) =
      fluxDiv (realWave t h k) (realWave t k (Δ h)) x := by
  have hd : DifferentiableAt ℝ (Function.uncurry (energy h k)) (t, x) :=
    (contDiff_energy h k).differentiable (by simp) (t, x)
  have hp : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : Space n)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have ht : HasDerivAt (fun s ↦ energy h k s x)
      (fderiv ℝ (Function.uncurry (energy h k)) (t, x) (1, 0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (r, x)) t hp
  exact ht.unique (hasDerivAt_energy h k t x)

end Strauss.Free
