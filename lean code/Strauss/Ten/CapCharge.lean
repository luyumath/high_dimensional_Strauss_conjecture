module

public import Strauss.Ten.PointCharge

/-! Lemma 5.A5(2,3). Sum the truncated coefficients, keeping the first-order term separate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s μ β R x : ℝ} {w : ℝ → ℝ} {m j : ℕ}

def tailFactor (s μ : ℝ) : ℝ := 1/(4*μ-2*s) + 1/(2*s)

theorem tailFactor_pos (hs : 0 < s) (hμ : s < 2*μ) : 0 < tailFactor s μ :=
  add_pos (one_div_pos.mpr (by linarith)) (one_div_pos.mpr (by positivity))

theorem measurable_capStep (μ a : ℝ) (j : ℕ) :
    Measurable fun h : ℝ ↦ capPower μ (a*h^j) :=
  measurable_const.min ((measurable_const.mul (measurable_id.pow_const j)).pow_const μ)

theorem measurable_jetCaps (m : ℕ) (μ : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    Measurable (jetCaps m μ w x) :=
  Finset.measurable_sum _ (fun i _ ↦ measurable_capStep _ _ i)

theorem stepMass_higher_cap (hs : 0 < s) (hμ : s < 2*μ) (hR : 0 ≤ R) (hj : 2 ≤ j)
    (w : ℝ → ℝ) (x : ℝ) :
    stepMass s (Ioi R) (fun h ↦ capPower μ (jetSize w x j * h^j)) ≤
    ENNReal.ofReal (tailFactor s μ * |iteratedDeriv j w x|^(2*s/j)) := by
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := by linarith
  have hμ₀ : 0 < μ := by linarith
  have hden : 4*μ-2*s ≤ 2*(j:ℝ)*μ-2*s := by nlinarith
  have hp : 0 < 4*μ-2*s := by linarith
  refine (stepMass_mono_set s _ (Ioi_subset_Ioi hR)).trans ?_
  rw [stepMass_cap hs hμ hj (jetSize_nonneg _ _ _), mul_comm (tailFactor s μ)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (Real.rpow_le_rpow (jetSize_nonneg _ _ _) (jetSize_le _ _ _) (by positivity))
    (add_le_add (one_div_le_one_div_of_le hp hden) le_rfl)
    (add_nonneg (one_div_nonneg.mpr (hp.le.trans hden)) (by positivity)) (by positivity)

theorem stepMass_higher_caps (hs : 0 < s) (hμ : s < 2*μ) (hR : 0 ≤ R)
    (β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.Icc 2 m, stepMass s (Ioi R) (fun h ↦ capPower μ (jetSize w x j * h^j))) ≤
    ENNReal.ofReal (tailFactor s μ) * pointCharge s β m w x := by
  have hp := tailFactor_pos hs hμ
  refine (Finset.sum_le_sum (fun j hj ↦
    stepMass_higher_cap hs hμ hR (Finset.mem_Icc.mp hj).1 w x)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hp.le (by positivity)),
    ← Finset.mul_sum, ENNReal.ofReal_mul hp.le]
  exact mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (upperDerivs_le s β m w x)).trans
    (charge_le_point _ _ _ _ _))

def capsConst (s μ : ℝ) : ℝ :=
  3 * ((16:ℝ)^(2*s) / (2*(s-μ)) + tailFactor s μ)

theorem capsConst_pos (hs : 0 < s) (hμ : s < 2*μ) (hμs : μ < s) :
    0 < capsConst s μ := by
  have h₁ := tailFactor_pos hs hμ
  have h₂ : 0 < s-μ := by linarith
  unfold capsConst
  positivity

theorem stepMass_jetCaps (hs : 0 < s) (hμ : s < 2*μ) (hμs : μ < s)
    (hm₁ : 1 ≤ m) (hm : m ≤ 3) (hR : 0 < R) (hb : jetBound m |w x| (jetSize w x) R)
    (hv : |w x|^(2*μ) * R^(-(2*s)) ≤ (16:ℝ)^(2*s) * lineCharge s β m w x) :
    stepMass s (Ioi R) (jetCaps m μ w x) ≤ ENNReal.ofReal (capsConst s μ) *
      pointCharge s β m w x := by
  have hq : 0 < 2*(s-μ) := by linarith
  have h₁ := (stepMass_linear_le hR hμs (by linarith) (jetSize_nonneg _ _ _)
    (jet_first_le hm₁ hR hb)).trans (charge_div_bound (by positivity) hq hv)
  have h₂ := stepMass_higher_caps hs hμ hR.le β m w x
  have htot := scaled_sum_bound (div_nonneg (by positivity) hq.le) (tailFactor_pos hs hμ).le h₁ h₂
  refine (stepMass_sum s measurableSet_Ioi (Ioi_subset_Ioi hR.le) (Finset.Icc 1 m)
    (fun j h ↦ capPower μ (jetSize w x j * h^j)) (fun _ _ ↦ measurable_capStep _ _ _)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, sum_orders_split hm₁, capsConst,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat, mul_assoc]
  exact mul_le_mul' (by exact_mod_cast hm : (m:ℝ≥0∞) ≤ 3) htot

end Strauss.Ten
