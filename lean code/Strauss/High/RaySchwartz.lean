module

public import Strauss.High.DecayFromRays
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each derivative along a ray costs at most one power of the frequency. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


theorem schwartz_jet_bound (F : 𝓢(Space n, ℂ)) (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ ξ : Space n,
      (1+‖ξ‖)^D * ‖iteratedFDeriv ℝ j F ξ‖ ≤ C := by
  let C := (2:ℝ)^D * ((Finset.Iic (D,k)).sup fun i => SchwartzMap.seminorm ℝ i.1 i.2) F
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro j hj ξ
  exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (D,k))
    (k := D) (n := j) le_rfl hj F ξ).trans (le_max_right 0 C)

theorem ray_derivative_le (F : 𝓢(Space n, ℂ)) (v : Space n) (j : ℕ) (ρ : ℝ) :
    ‖iteratedDeriv j (fun r : ℝ => F (r • v)) ρ‖ ≤
      ‖iteratedFDeriv ℝ j F (ρ • v)‖ * ‖v‖^j := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ j ((F : Space n → ℂ) ∘ L) ρ‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (F.smooth ⊤) ρ (by simp)]
  have h := (iteratedFDeriv ℝ j F (L ρ)).norm_compContinuousLinearMap_le (fun _ => L)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, L,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.norm_toSpanSingleton] using h

end Strauss.High.Grid
end
