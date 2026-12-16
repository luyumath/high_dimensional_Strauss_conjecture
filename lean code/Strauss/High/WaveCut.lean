module

public import Strauss.High.CutPatch
public import Strauss.High.Reuse.LaplacianProduct
public import PDE.FDeriv.Laplacian.Congruence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! The translated product rule and the two spatial cutoff terms of Section 3.3 (4). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {κ R L : ℝ}

theorem wave_translate (f : ℝ → Space n → ℝ) (t : ℝ) (z x : Space n)
    (hf : ContDiff ℝ 2 (f t)) :
    TauCeti.waveOp (fun s y => f s (y - z)) t x = TauCeti.waveOp f t (x - z) := by
  have hs : ContDiff ℝ 2 (fun y => f t (y - z)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  rw [wave_coordinate _ _ _ hs, wave_coordinate _ _ _ hf,
    PDE.laplacian_comp_sub_right (f t) z x hf.contDiffAt]

def cutError (θ g : Space n → ℝ) (x : Space n) : ℝ :=
  2 * (∑ j, PDE.partialDeriv j θ x * PDE.partialDeriv j g x) + PDE.laplacian θ x * g x

theorem wave_cut (θ : Space n → ℝ) (f : ℝ → Space n → ℝ) (t : ℝ) (x : Space n)
    (hθ : ContDiff ℝ 2 θ) (hf : ContDiff ℝ 2 (f t)) :
    TauCeti.waveOp (fun s y => θ y * f s y) t x =
      θ x * TauCeti.waveOp f t x - cutError θ (f t) x := by
  have hs : ContDiff ℝ 2 (fun y => θ y * f t y) := hθ.mul hf
  rw [wave_coordinate _ _ _ hs, wave_coordinate _ _ _ hf,
    laplacian_mul hθ.contDiffAt hf.contDiffAt]
  simp only [deriv_const_mul_field', cutError]
  ring

theorem inner_space_smooth (a B b R L l t₀ t : ℝ) :
    ContDiff ℝ 2 (innerCorrection (n := n) a B b R L l t₀ t) :=
  contDiff_const.mul ((scaledP_smooth a B R l).of_le (by norm_num))

theorem wave_patchTest (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) (t : ℝ) (x : Space n) :
    let f := innerCorrection (n := n) a B b R L l (i.1*L)
    let y := x - cubeCenter R i.2
    Weak.wave (patchTest hκ hκ' hR hL a B b l i) (t,x) =
      spaceCut hκ R y * TauCeti.waveOp f t y - cutError (spaceCut hκ R) (f t) y := by
  let f := innerCorrection (n := n) a B b R L l (i.1*L)
  have hθ : ContDiff ℝ 2 (spaceCut (n := n) hκ R) :=
    (spaceCut_smooth hκ R).of_le (by norm_num)
  have hf : ContDiff ℝ 2 (f t) := inner_space_smooth _ _ _ _ _ _ _ _
  dsimp only
  rw [wave_test]
  exact (wave_translate (fun s y => spaceCut hκ R y * f s y) t
    (cubeCenter R i.2) x (hθ.mul hf)).trans (wave_cut _ f t _ hθ hf)

theorem cut_residual_identity {p K d : ℝ} {θ : Space n → ℝ} {f : ℝ → Space n → ℝ}
    (t : ℝ) (x : Space n) (hθ : 0 ≤ θ x) (hf : 0 ≤ f t x) :
    θ x * TauCeti.waveOp f t x - cutError θ (f t) x -
        K * ((θ x * f t x)^p + d * (θ x * f t x)) =
      θ x * (TauCeti.waveOp f t x - K * (f t x^p + d * f t x)) +
        K * (θ x - θ x^p) * f t x^p - cutError θ (f t) x := by
  rw [Real.mul_rpow hθ hf]
  ring

end Strauss.High.Grid
end
