module

public import Strauss.High.WeightedPatch
public import Strauss.High.PositivePatch
public import Strauss.High.WeightedGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform constants for the weighted patch from the unweighted positive patch. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

theorem weighted_patch_of_bounds (hp : 1 < p) (patch : HasPatches n p hp δ c C)
    (hR : 0 < R) (hRL : R ≤ L) (hM : 0 ≤ M) (hz : 0 < z)
    (hsize : M^(p-1)*R^2 ≤ 1) (hδ : z * R^(alpha p hp + 2) ≤ δ)
    (hW : IsWeight W) (hΩ : Ω ∈ Ioc (0:ℝ) 1)
    (hw : ∀ y ∈ cylinder L R i, Ω/2 ≤ W y ∧ W y ≤ Ω) :
    ∃ u, IsWeightedPatch p hp W L R M (c/2) C z i u := by
  obtain ⟨hm,hz',hs,hd⟩ := patch_size_div hp (one_le_weightAmplitude hp hΩ) hM hz hR hsize hδ
  obtain ⟨u,hu⟩ := patch L R _ _ i hR hRL hm hz' hs hd
  exact ⟨weightAmplitude p Ω • u,rescale_patch hp hM hW hΩ.1 hw hu⟩

theorem positive_weighted_patch (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let hp₁ := one_lt_of_pConf_lt hp
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ (a b L R M z : ℝ) (i : Index n), 0 ≤ a → 0 ≤ b → 0 < R → R ≤ L →
      0 ≤ M → 0 < z → M^(p-1)*R^2 ≤ 1 → z * R^(alpha p hp₁ + 2) ≤ δ →
      (let Ω := cylinderPeak a b L R i
       Ω ∈ Ioc (0:ℝ) 1 ∧ ∀ y ∈ cylinder L R i, Ω/2 ≤ weight a b y ∧ weight a b y ≤ Ω) →
      ∃ u, IsWeightedPatch p hp₁ (weight a b) L R M (c/2) C z i u := by
  obtain ⟨δ,c,C,hδ,hc,hC,h⟩ := positive_patch hn hp
  refine ⟨δ,c,C,hδ,hc,hC,?_⟩
  intro a b L R M z i ha hb hR hRL hM hz hs hd hw
  exact weighted_patch_of_bounds (one_lt_of_pConf_lt hp) h hR hRL hM hz hs hd
    (isWeight_weight n ha hb) hw.1 hw.2

end Strauss.High.Grid
end
