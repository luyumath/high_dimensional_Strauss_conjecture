module

public import Strauss.High.MeshBelow
public import Strauss.High.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The selected grid and the same weight comparison on all its closed cylinders. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

theorem choose_weighted_grid (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hδ : 0 < δ)
    (he : ContinuousOn E {y | 0 ≤ y.1}) (hw : ContinuousOn w {y | 0 < y.1})
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ E (t,x)) (hzero : ∀ x, E (0,x) = 0)
    (htail : Tendsto (weighted (total E)) atTop (𝓝 0)) (hm : 0 < maxMass (total E))
    (hK : IsCompact K) (hKp : K ⊆ positive E) :
    ∃ (F : Set (ℝ × Space n)) (L R M : ℝ) (s : Finset (Index n)),
      IsCompact F ∧ K ⊆ F ∧
      (∀ t ≥ 0, Real.exp (-t) * missed E F t ≤ maxMass (total E) / 2) ∧
      0 < L ∧ 0 < R ∧ R ≤ L ∧ R ≤ σ ∧ 0 ≤ M ∧
      R^2 / L^2 + M^(p-1) * R^2 ≤ gamma0 p c C ∧ M^(p-1) * R^2 ≤ 1 ∧
      (s : Set (Index n)) = selected F L R ∧
      (∀ i ∈ s, let Ω := cylinderPeak a b L R i
        Ω ∈ Ioc (0:ℝ) 1 ∧ ∀ z ∈ cylinder L R i, Ω/2 ≤ weight a b z ∧ weight a b z ≤ Ω) ∧
      ∀ i ∈ s, cylinder L R i ⊆ positive E ∧ 0 < xi E L R i ∧
        xi E L R i * R^(alpha p hp + 2) ≤ δ ∧
        ∀ y ∈ cylinder L R i, xi E L R i ≤ E y ∧ E y ≤ 2 * xi E L R i ∧ |w y| ≤ M := by
  obtain ⟨_,_,hg,hg',_⟩ := rates hp hc hC
  obtain ⟨F,hF,hne,hKF,hpF,hmiss⟩ := compact_mass he hout hn hzero htail hm hK hKp
  have hE : ContinuousOn E {y | 0 < y.1} := he.mono fun y hy => show 0 ≤ y.1 from (show 0 < y.1 from hy).le
  have hd : 0 < Real.log 2 / (1 + 3*b + a*Real.sqrt n) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨_,L,R,M,s,_,_,hup,_,hM,hL,hLd,hR,hRL,hRσ,hsmall,hsize,hs,hi⟩ :=
    mesh_below hd hp hσ hδ hg hg' hF hne hpF hE hw
  refine ⟨F,L,R,M,s,hF,hKF,hmiss,hL,hR,hRL,hRσ,hM,hsmall,hsize,hs,?_,
    fun i h => ⟨(hi i h).1.trans hup,(hi i h).2⟩⟩
  intro i h
  obtain ⟨y,_,hy⟩ := hit hL (show i ∈ selected F L R by rw [← hs]; exact h)
  exact cylinder_weight_bounds ha hb hR.le ⟨y,hy⟩
    (fun z hz => (hup ((hi i h).1 hz)).1.le) (weight_mesh n ha hb hR.le hRL hLd)

end Strauss.High.Grid
end
