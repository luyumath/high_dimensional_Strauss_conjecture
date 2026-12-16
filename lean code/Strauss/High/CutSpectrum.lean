module

public import Strauss.High.RayProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cutoff profiles including the radial Jacobian and the velocity multiplier. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


def cutPower (d : ℕ) (r : ℝ) : ℂ := (annulusCut r : ℂ) * (r:ℂ)^d

theorem cutPower_smooth (d : ℕ) : ContDiff ℝ ∞ (cutPower d) :=
  (Complex.ofRealCLM.contDiff.comp annulusCut_smooth).mul
    (Complex.ofRealCLM.contDiff.pow d)

theorem cutPower_support (d : ℕ) : tsupport (cutPower d) ⊆ Icc (1/2) 2 := by
  apply PaleyWiener.tsupport_subset_Icc_iff_isSupportedOnIcc.mpr
  intro r hr
  have hz : annulusCut r = 0 := by
    by_contra h
    exact hr (Ioo_subset_Icc_self (annulusCut_compact.2 (subset_tsupport _ h)))
  simp [cutPower, hz]

def cutSpectrum (F : 𝓢(Space n, ℂ)) (d : ℕ) (N : ℝ)
    (y : sphere (0 : Space n) 1) (r : ℝ) : ℂ :=
  cutPower d r * F (r • (N • (y : Space n)))

theorem cutSpectrum_bound (F : 𝓢(Space n, ℂ)) (d k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N →
      RayBounds k (C / (1+N)^D) (cutSpectrum F d N) := by
  obtain ⟨A, hA, hu⟩ := interval_jet_bound (cutPower_smooth d) k
  obtain ⟨B, hB, hv⟩ := schwartz_ray_bound F k D
  refine ⟨2^k * A * B, by positivity, ?_⟩
  intro N hN y
  have hf : ContDiff ℝ ∞ (fun r : ℝ => F (r • (N • (y : Space n)))) :=
    (F.smooth ⊤).comp (contDiff_id.smul contDiff_const)
  refine ⟨(cutPower_smooth d).mul hf, tsupport_mul_subset_left.trans (cutPower_support d), ?_⟩
  intro j hj ρ hρ
  have hb (i : ℕ) (hi : i ≤ k) :
      ‖iteratedDeriv i (fun r : ℝ => F (r • (N • (y : Space n)))) ρ‖ ≤ B / (1+N)^D := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hv N hN y i hi ρ hρ
  rw [mul_div_assoc]
  exact product_deriv_le (cutPower_smooth d) hf hA (by positivity)
    hj (fun i hi => hu i hi ρ hρ) hb

end Strauss.High.Grid
end
