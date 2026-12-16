module

public import Strauss.High.RescaledSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single weighted correction, with all constants independent of the cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

structure IsWeightedPatch (p : ℝ) (hp : 1 < p) (W : ℝ × Space n → ℝ)
    (L R M c C z : ℝ) (i : Index n) (u : SpacetimeTest n) : Prop where
  supp : tsupport (⇑u) ⊆ outer L i.1 ×ˢ cube R i.2
  pos : ∀ y, 0 ≤ u y
  point : ∀ t ∈ outer L i.1, ∀ x ∈ cube R i.2,
    patchCoeff p * W (t,x) * (u (t,x)^p + M^(p-1)*u (t,x)) - z/6 ≤ wave u (t,x)
  low : ∀ t ≥ 0, t ∈ core L i.1 →
    c * (z * volume.real (cube R i.2)) ≤ ∫ x, W (t,x) * u (t,x)^p
  high : ∀ t ≥ 0, (∫ x, weightedCost p hp (W (t,x)) R (u (t,x)) (field u (t,x)) +
    L^2/R^2 * |dt (dt u) (t,x)|) ≤ C * (z * volume.real (cube R i.2))

theorem IsWeightedPatch.closed {hp : 1 < p} (h : IsWeightedPatch p hp W L R M c C z i u) :
    tsupport (⇑u) ⊆ cylinder L R i :=
  h.supp.trans (Set.prod_mono (outer_closed L _) (cube_subset R _))

theorem rescale_patch (hp : 1 < p) (hM : 0 ≤ M) (hW : IsWeight W) (hΩ : 0 < Ω)
    (hw : ∀ y ∈ cylinder L R i, Ω/2 ≤ W y ∧ W y ≤ Ω)
    (hu : IsPatch p hp L R (M / weightAmplitude p Ω) c C (z / weightAmplitude p Ω) i u) :
    IsWeightedPatch p hp W L R M (c/2) C z i (weightAmplitude p Ω • u) := by
  let A := weightAmplitude p Ω
  have hA : 0 < A := Real.rpow_pos_of_pos hΩ _
  have hmul (d : ℝ) : A * (d * (z/A * volume.real (cube R i.2))) =
      d * (z * volume.real (cube R i.2)) := by
    rw [mul_left_comm A, ← mul_assoc A, mul_div_cancel₀ _ hA.ne']
  refine ⟨(test_smul_support A u).trans hu.supp,
    fun y => mul_nonneg hA.le (hu.pos y), ?_, ?_, ?_⟩
  · intro t ht x hx
    have hy : (t,x) ∈ cylinder L R i := ⟨outer_closed L _ ht,cube_subset R _ hx⟩
    rw [wave_smul, test_smul, test_smul]
    exact patch_point_scale hp hΩ hM (hu.pos _) (hw _ hy).2 (hu.point t ht x hx)
  · intro t ht hcore
    have hl := rescaled_lower_integral hp hW hΩ (fun _ hy => (hw _ hy).1) hu.closed hu.pos ht
    refine le_trans ?_ hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.low t hcore) (half_pos hA).le)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hmul]
  · intro t ht
    have hh := rescaled_upper_integral hp hW hΩ (fun _ hy => (hw _ hy).2)
      hu.closed hu.pos ht L R
    exact hh.trans ((mul_le_mul_of_nonneg_left (hu.high t) hA.le).trans_eq (hmul C))

end Strauss.High.Grid
end
