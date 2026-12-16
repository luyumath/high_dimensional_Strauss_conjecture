module

public import Strauss.High.CutBounds
public import Strauss.High.BarrierInitial
public import Strauss.High.BarrierLower
public import Strauss.High.BarrierPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The zero-data auxiliary function and its weight in Section 3.1. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrier_tsupport (a R b : ℝ) :
    tsupport (barrierPhi (n := n) a R b) ⊆ {z | ‖z.2‖ ≤ z.1+R} ∧
    tsupport (barrierPsi (n := n) a R b) ⊆ {z | ‖z.2‖ ≤ z.1+R} := by
  have hc : IsClosed {z : ℝ × Space n | ‖z.2‖ ≤ z.1+R} :=
    isClosed_le continuous_snd.norm (continuous_fst.add continuous_const)
  constructor
  · apply closure_minimal _ hc
    exact fun z hz => le_of_not_gt (fun h => hz (barrier_outside (z := z) a b h.le).1)
  · apply closure_minimal _ hc
    exact fun z hz => le_of_not_gt (fun h => hz (barrier_outside (z := z) a b h.le).2)

theorem barrier_lower_both (n : ℕ) (ha : 0 < a) (hR : 0 < R) (hbR : b < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ 0, ∀ x : Space n, ‖x‖ ≤ t+b →
      c*t*(1+t)^(-a-3) ≤ barrierPsi a R b (t,x) ∧
      (1 ≤ t → c*t^(-a) ≤ barrierPhi a R b (t,x)) := by
  let c := (2*(1+R)^2)^(-(a+3)/2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min c (c*(2:ℝ)^(-a-3)), lt_min hc (by positivity), ?_⟩
  intro t ht x hx
  refine ⟨?_,fun ht' => ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ht) (by positivity)).trans
      (barrierPsi_lower (z := (t,x)) ha hR hbR ht hx)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg ht _)).trans (barrierPhi_lower (z := (t,x)) ha hR hbR ht' hx)

theorem subbarrier (hn : 11 ≤ n) (hpc : pConf n (by omega) < p)
    (hb : 0 < b) (hbR : b < R) :
    let a := alpha p (one_lt_of_pConf_lt hpc)
    let Φ := barrierPhi (n := n) a R b
    let Ψ := barrierPsi (n := n) a R b
    ContDiffOn ℝ ∞ Φ (forwardDomain n) ∧ ContDiffOn ℝ ∞ Ψ (forwardDomain n) ∧
    tsupport Φ ⊆ {z | ‖z.2‖ ≤ z.1+R} ∧ tsupport Ψ ⊆ {z | ‖z.2‖ ≤ z.1+R} ∧
    (∀ x, Φ (0,x) = 0 ∧ (∀ v, forwardD v Φ (0,x) = 0) ∧
      (∀ v v', forwardD v (forwardD v' Φ) (0,x) = 0)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ≥ 0, ∀ x : Space n,
      Φ (t,x) ∈ Icc 0 1 ∧ Ψ (t,x) ∈ Icc 0 1 ∧
      |forwardWave Φ (t,x)| ≤ C ∧ Φ (t,x) = t^2*Ψ (t,x) ∧
      3/2*Ψ (t,x) ≤ forwardWave Φ (t,x) ∧ Φ (t,x)^p ≤ Ψ (t,x) ∧
      (‖x‖ ≤ t+b → c*t*(1+t)^(-a-3) ≤ Ψ (t,x) ∧
        (1 ≤ t → c*t^(-a) ≤ Φ (t,x))) := by
  let hp := one_lt_of_pConf_lt hpc
  have ha : 0 < alpha p hp := div_pos zero_lt_two (sub_pos.mpr hp)
  have ham := (pConf_lt_iff_alpha_lt_m (n := n) (by omega) hp).mp hpc
  obtain ⟨c,hc,hl⟩ := barrier_lower_both n ha (hb.trans hbR) hbR
  obtain ⟨C,hC,hu⟩ := barrierPhi_wave_bounded hn ha ham hb hbR
  obtain ⟨hs,hs'⟩ := barrier_tsupport (n := n) (alpha p hp) R b
  refine ⟨barrierPhi_smooth _ hb hbR, barrierPsi_smooth _ hb hbR,
    hs, hs', barrierPhi_initial _ hb hbR, c, C, hc, hC, ?_⟩
  intro t ht x
  have hz : (t,x) ∈ forwardDomain n := ht
  exact ⟨⟨(barrierPhi_bounds ha hb hbR hz).1, barrierPhi_le_one ha hb hbR hz⟩,
    ⟨(barrierPsi_bounds ha hb hbR hz).1, barrierPsi_le_one ha hb hbR hz⟩,
    hu t ht x, barrierPhi_eq _ _ _ _, barrierPhi_wave_lower hn ha ham hb hbR ht x,
    barrierPhi_power_le hp hb hbR hz, hl t ht x⟩

end Strauss.High.Grid
end
