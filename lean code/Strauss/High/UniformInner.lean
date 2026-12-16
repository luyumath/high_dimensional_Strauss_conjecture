module

public import Strauss.High.InnerCorrection
public import Strauss.High.SpatialCut
public import Strauss.High.Amplitude

/-! Uniform choices in the order of Section 3.3, before choosing a cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

theorem uniform_inner (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ A C B κ b : ℝ, 0 < A ∧ 0 < C ∧ 0 < B ∧ 0 < κ ∧ κ < 1/4 ∧ 0 < b ∧
      2*A + 2*patchCoeff p ≤ 2*((n : ℝ)-4)*B ∧ 5*B*κ^2 ≤ 1 ∧
      (2 : ℝ)^p * patchCoeff p * b^(p-1) ≤ ((n : ℝ)-1)/2 ∧
      (∀ t₀ L : ℝ, 0 < L → ∀ t : ℝ,
        -A / L^2 * timeCut t₀ L t ≤ deriv (deriv (timeCut t₀ L)) t ∧
        |deriv (timeCut t₀ L) t| + L * |deriv (deriv (timeCut t₀ L)) t| ≤ C/L) ∧
      ∀ R L l M : ℝ, 0 < R → R ≤ L → 0 < l → l ≤ κ*R →
        0 ≤ M → M^(p-1)*R^2 ≤ 1 → ∀ t₀ t : ℝ, ∀ x : Space n, ‖x‖ ≤ 2*κ*R →
        let f := innerCorrection (n := n) (alpha p (one_lt_of_pConf_lt hp)) B b R L l t₀
        patchCoeff p * (f t x ^ p + M^(p-1) * f t x) ≤ TauCeti.waveOp f t x := by
  obtain ⟨A,C,hA,hC,ht⟩ := timeCut_estimates
  obtain ⟨B,hB,hB'⟩ := choose_profile_coeff hn (one_lt_of_pConf_lt hp) hA
  obtain ⟨κ,hκ,hκ',hκ''⟩ := choose_kappa hB
  obtain ⟨b,hb,hb'⟩ := choose_amplitude hn (one_lt_of_pConf_lt hp)
  refine ⟨A,C,B,κ,b,hA,hC,hB,hκ,hκ',hb,hB',hκ'',hb',ht,?_⟩
  intro R L l M hR hRL hl hsmall hm hM t₀ t x hx
  exact innerCorrection_bound hn hp hA hB hB' hκ'' hb hb' hR hRL hl hsmall hm hM
    t₀ t (ht t₀ L (hR.trans_le hRL) t).1 hx

end Strauss.High.Grid
end
