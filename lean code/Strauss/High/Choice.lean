module

public import Strauss.High.Balance

/-! One simultaneous choice of the compact set, cylinders and constants for Sections 3.4–3.5. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Filter Topology
variable {n : ℕ} {r p c C σ δ : ℝ} {K : Set (ℝ × Space n)} {E w : ℝ × Space n → ℝ}

/-- The output is chosen before t,D,B. In particular neither of the constants
in the contraction depends on K or σ. The zero-mass case needs no grid. -/
theorem choose_grid (hp : 1 < p) (hc : 0 < c) (hC : 0 < C) (hσ : 0 < σ) (hδ : 0 < δ)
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
      ∀ i ∈ s, cylinder L R i ⊆ positive E ∧ 0 < xi E L R i ∧
        xi E L R i * R^(alpha p hp + 2) ≤ δ ∧
        ∀ y ∈ cylinder L R i, xi E L R i ≤ E y ∧ E y ≤ 2 * xi E L R i ∧ |w y| ≤ M := by
  obtain ⟨_,_,hg,hg',_⟩ := rates hp hc hC
  obtain ⟨F,hF,hne,hKF,hpF,hmiss⟩ := compact_mass he hout hn hzero htail hm hK hKp
  have hE : ContinuousOn E {y | 0 < y.1} := he.mono fun y hy => show 0 ≤ y.1 from (show 0 < y.1 from hy).le
  obtain ⟨_,L,R,M,s,_,_,hup,_,hM,hL,hR,hRL,hRσ,hsmall,hsize,hs,hi⟩ :=
    mesh hp hσ hδ hg hg' hF hne hpF hE hw
  exact ⟨F,L,R,M,s,hF,hKF,hmiss,hL,hR,hRL,hRσ,hM,hsmall,hsize,hs,
    fun i h => ⟨(hi i h).1.trans hup,(hi i h).2⟩⟩

end Strauss.High.Grid
end
