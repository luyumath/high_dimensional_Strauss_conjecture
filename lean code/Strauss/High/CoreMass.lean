module

public import Strauss.High.CoreSlice
public import Strauss.High.Reuse.MeshVolume
public import Strauss.High.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Lower bound for the spatial integral of the p-th power in Section 3.3 (5). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}

theorem core_mass_scale (n : ℕ) (hp : 1 < p) (hl : 0 < l) :
    l^n * (l^(-alpha p hp))^p = l^(nu n p hp) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl, neg_mul,
    alpha_mul_p hp, nu]
  ring_nf

def coreMassCoeff (n : ℕ) (p b τ : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : Space n) 1) * (coreValue n b)^p * τ / 2^n

theorem coreMassCoeff_pos (n : ℕ) (p : ℝ) {τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    0 < coreMassCoeff n p b τ := by
  have := unit_ball_volume_pos n
  have := coreValue_pos n hb
  unfold coreMassCoeff
  positivity

theorem patch_low (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hκ' : κ < 1/4)
    (hR : 0 < R) (hL : 0 < L) (hB : 0 < B) (hb : 0 < b) (hl : 0 < l)
    (hsmall : l ≤ κ*R) (i : Index n) {τ ξ : ℝ} (heq : l^(nu n p hp) = τ*ξ*R^n)
    (ht : t ∈ core L i.1) :
    let u := patchTest hκ hκ' hR hL (alpha p hp) B b l i
    (∀ y, 0 ≤ u y) →
    coreMassCoeff n p b τ * (ξ * volume.real (cube R i.2)) ≤ ∫ x, u (t,x) ^ p := by
  intro u hu
  let s := Metric.closedBall (cubeCenter R i.2) l
  have hi := (cost_integrable (R := R) hp (test_slice u t) (field_slice u t)).1
  have hc := coreValue_pos n hb
  calc
    _ = ∫ _x in s, (coreValue n b * l^(-alpha p hp))^p := by
      rw [setIntegral_const, smul_eq_mul, ball_volume hl, Real.mul_rpow hc.le (by positivity)]
      rw [show l^n * volume.real (Metric.ball (0 : Space n) 1) *
          (coreValue n b ^ p * (l ^ (-alpha p hp)) ^ p) =
          volume.real (Metric.ball (0 : Space n) 1) * coreValue n b ^ p *
          (l^n * (l^(-alpha p hp))^p) by ring]
      rw [core_mass_scale n hp hl, heq, coreMassCoeff, cube_volume hR, mul_pow]
      field_simp
    _ ≤ ∫ x in s, u (t,x)^p := by
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        hi.integrableOn measurableSet_closedBall fun x hx => ?_
      exact Real.rpow_le_rpow (by positivity)
        (patch_central hn hκ hκ' hR hL hB hb hl hsmall _ i ht hx) (zero_le_one.trans hp.le)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun x =>
      Real.rpow_nonneg (hu (t,x)) _)

end Strauss.High.Grid
end
