module

public import Strauss.Ten.SphereOsc
public import Strauss.Ten.Vendor.TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues

/-! Jacobi formula for the derivatives of the angular weight in the interior of the interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def latitudeProduct (z : ℝ) : ℝ := (1-z)^((7:ℝ)/2) * (1+z)^((7:ℝ)/2)

theorem latitude_eqOn_product : EqOn latitude latitudeProduct (Ioo (-1) 1) := by
  intro z hz
  rw [latitude,latitudeProduct,show 1-z^2 = (1-z)*(1+z) by ring,
    Real.mul_rpow (sub_nonneg.mpr hz.2.le) (by linarith [hz.1] : 0 ≤ 1+z)]

theorem latitude_eq_jet (j : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    iteratedDeriv j latitude z = iteratedDeriv j latitudeProduct z :=
  (latitude_eqOn_product.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)).iteratedDeriv_eq j

theorem latitude_hasDeriv (j : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (iteratedDeriv j latitude) (iteratedDeriv (j+1) latitude z) z := by
  rw [latitude_eq_jet (j+1) hz]
  unfold latitudeProduct
  rw [Polynomial.iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ _ hz]
  exact (Polynomial.hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow
    (7/2) (7/2) j hz).congr_of_eventuallyEq
    ((latitude_eqOn_product.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)).iteratedDeriv j)

theorem latitude_extension {j : ℕ} (hj : j < 4) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) ∧ g (-1) = 0 ∧ g 1 = 0 ∧
      EqOn g (iteratedDeriv j latitude) (Ioo (-1) 1) := by
  obtain ⟨g,hg,hl,hr,he⟩ := Polynomial.exists_continuousOn_iteratedDeriv_jacobiWeight
    (α := -(1/2)) (β := -(1/2)) (by norm_num) (by norm_num) hj
  rw [show ((4:ℕ):ℝ) + -(1/2) = 7/2 by norm_num] at he
  exact ⟨g,hg,hl,hr,fun z hz ↦ (he hz).trans (latitude_eq_jet j hz).symm⟩

theorem latitude_four {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    iteratedDeriv 4 latitude z = 384 * (1-z^2) ^ (-(1/2:ℝ)) *
      (Polynomial.jacobi (-(1/2)) (-(1/2)) 4).eval z := by
  rw [latitude_eq_jet 4 hz]
  unfold latitudeProduct
  rw [Polynomial.iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ _ hz,
    show 7/2-((4:ℕ):ℝ) = -(1/2) by norm_num,
    show 1-z^2 = (1-z)*(1+z) by ring, Real.mul_rpow (sub_nonneg.mpr hz.2.le)
      (by linarith [hz.1] : 0 ≤ 1+z)]
  norm_num [Nat.factorial]

end Strauss.Ten
