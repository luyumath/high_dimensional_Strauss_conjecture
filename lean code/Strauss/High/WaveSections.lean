module

public import Strauss.Weak.TestDerivatives
public import TauCeti.Analysis.PDE.Wave.Operator
public import PDE.FDeriv.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Agreement of the spatial coordinate convention, the canonical Laplacian, and the wave operator used in the weak identity. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

theorem wave_coordinate (f : ℝ → Space n → ℝ) (t : ℝ) (x : Space n)
    (h : ContDiff ℝ 2 (f t)) :
    TauCeti.waveOp f t x =
      deriv (deriv (fun s => f s x)) t - PDE.laplacian (f t) x := by
  rw [TauCeti.waveOp_def, h.contDiffAt.coordinate_laplacian_eq_laplacian]

theorem wave_test (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    Weak.wave ψ (t,x) = TauCeti.waveOp (fun s y => ψ (s,y)) t x := by
  have hc : ContDiff ℝ 2 (fun y : Space n => ψ (t,y)) :=
    (ψ.contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  rw [Weak.wave_apply, wave_coordinate _ _ _ hc]
  simp only [Weak.dx_apply, PDE.laplacian, PDE.partialDeriv]

theorem wave_product (b : ℝ) (v : ℝ → ℝ) {P : Space n → ℝ}
    (hP : ContDiff ℝ 2 P) (t : ℝ) (x : Space n) :
    TauCeti.waveOp (fun s y => b * v s * P y) t x =
      b * (deriv (deriv v) t * P x - v t * PDE.laplacian P x) := by
  rw [wave_coordinate _ _ _ (contDiff_const.mul hP)]
  simp only [deriv_mul_const_field', deriv_const_mul_field', PDE.laplacian_const_smul]
  ring

end Strauss.High.Grid
end
