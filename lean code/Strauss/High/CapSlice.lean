module

public import Strauss.High.CapBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular density after v = 1 − cos θ, in the two regions of the light cone. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {μ k P Y N r t R v D A C : ℝ}

def capSlice (μ k N t r v : ℝ) : ℝ :=
  (1+N*|t-r+r*v|)^(-k)*(v*(2-v))^(μ-1)

theorem capSlice_integrable (hμ : 1 ≤ μ) (hN : 0 ≤ N) :
    IntegrableOn (capSlice μ k N t r) (Ioc 0 2) := by
  have ha : Continuous (fun v => 1+N*|t-r+r*v|) :=
    continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)).abs)
  have hw : Continuous (fun v : ℝ => v*(2-v)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hc : Continuous (capSlice μ k N t r) :=
    (ha.rpow_const (fun _ => Or.inl (by positivity))).mul
      (hw.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hμ)))
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem cap_density (hμ : 1 ≤ μ) (hv : v ∈ Ioc (0:ℝ) 2) :
    0 ≤ (v*(2-v))^(μ-1) ∧ (v*(2-v))^(μ-1) ≤ 2^(μ-1)*v^(μ-1) := by
  have hv₀ := hv.1.le
  have hv₂ := sub_nonneg.mpr hv.2
  refine ⟨Real.rpow_nonneg (mul_nonneg hv₀ hv₂) _, ?_⟩
  rw [mul_comm v, Real.mul_rpow hv₂ hv₀]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hv₂ (sub_le_self _ hv₀) (sub_nonneg.mpr hμ))
      (Real.rpow_nonneg hv₀ _)

theorem cap_inside (hμ : 1 ≤ μ) (hN : 0 ≤ N) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hv : v ∈ Ioc (0:ℝ) 2) :
    capSlice μ k N t r v ≤ 2^(μ-1)*capKernel μ k (1+N*(t-r)) (N*r) v := by
  have h := add_nonneg (sub_nonneg.mpr hrt) (mul_nonneg hr hv.1.le)
  rw [capSlice, abs_of_nonneg h, capKernel, show 1+N*(t-r+r*v) = 1+N*(t-r)+N*r*v by ring]
  have hv₀ := hv.1.le
  have ht := sub_nonneg.mpr hrt
  exact (mul_le_mul_of_nonneg_left (cap_density hμ hv).2
    (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)

theorem exterior_phase (hk : 0 ≤ k) (hN : 0 ≤ N) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hrR : r ≤ t+R) (hv : 0 ≤ v) :
    (1+N*|t-r+r*v|)^(-k) ≤ (1+N*R)^k*(1+N*r*v)^(-k) := by
  have he : r*v ≤ |t-r+r*v|+R := by linarith [le_abs_self (t-r+r*v)]
  have hc : 1+N*r*v ≤ (1+N*R)*(1+N*|t-r+r*v|) := by
    nlinarith only [mul_le_mul_of_nonneg_left he hN,
      show 0 ≤ N*R*(N*|t-r+r*v|) by positivity]
  have ha := Real.rpow_le_rpow_of_nonpos (by positivity) hc (neg_nonpos.mpr hk)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ 1+N*R),
    ← div_eq_inv_mul] at ha
  rw [mul_comm ((1+N*R)^k)]
  exact (div_le_iff₀ (by positivity)).mp ha

theorem cap_outside (hμ : 1 ≤ μ) (hk : 0 ≤ k) (hN : 0 ≤ N) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hrR : r ≤ t+R) (hv : v ∈ Ioc (0:ℝ) 2) :
    capSlice μ k N t r v ≤ (2^(μ-1)*(1+N*R)^k)*capKernel μ k 1 (N*r) v := by
  have hv₀ := hv.1.le
  have he := exterior_phase hk hN hr hR hrR hv₀
  obtain ⟨h₀,h₁⟩ := cap_density hμ hv
  exact (mul_le_mul he h₁ h₀ (by positivity)).trans_eq (by unfold capKernel; ring)

end Strauss.High.Grid
end
