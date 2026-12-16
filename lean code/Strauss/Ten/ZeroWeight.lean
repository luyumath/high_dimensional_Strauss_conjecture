module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Strauss.Ten.Vendor.PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.SignedPower
import Strauss.Ten.Vendor.PDE.Analysis.Integration.SingularEndpoints
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Lemma 5.A3 (2). The regularized weight is controlled uniformly for every δ > 0. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Strauss.Ten

/-- The oriented primitive used at the zeros of a real function in 5.A3 (2). -/
def zeroPrimitive (δ β y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, (δ + |z|) ^ (-β)

variable {δ β s : ℝ}

theorem zeroPrimitive_hasDerivAt (hδ : 0 < δ) (β y : ℝ) :
    HasDerivAt (zeroPrimitive δ β) ((δ + |y|) ^ (-β)) y := by
  have hc : Continuous (fun z : ℝ ↦ (δ + |z|) ^ (-β)) :=
    ((continuous_const (y := δ)).add continuous_abs).rpow_const
      (fun z ↦ Or.inl (add_pos_of_pos_of_nonneg hδ (abs_nonneg z)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem zeroPrimitive_abs_le (hδ : 0 < δ) (hβ : 0 < β) (hb : β < 1)
    {y : ℝ} (hy : |y| ≤ 1) : |zeroPrimitive δ β y| ≤ (1 - β)⁻¹ := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |zeroPrimitive δ β x| ≤ (1 - β)⁻¹ := by
    intro x hx hx1
    have hc : Continuous (fun z : ℝ ↦ (δ + |z|) ^ (-β)) :=
      ((continuous_const (y := δ)).add continuous_abs).rpow_const
        (fun z ↦ Or.inl (add_pos_of_pos_of_nonneg hδ (abs_nonneg z)).ne')
    have hi : -1 < -β := by linarith
    have h0 : 0 < -β + 1 := by linarith
    unfold zeroPrimitive
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx (fun z _ ↦ by positivity))]
    calc
      _ ≤ ∫ z in (0 : ℝ)..x, z ^ (-β) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hx (hc.intervalIntegrable 0 x)
          (intervalIntegral.intervalIntegrable_rpow' hi)
        intro z hz
        exact Real.rpow_le_rpow_of_nonpos hz.1
          (by rw [abs_of_pos hz.1]; linarith) (by linarith)
      _ ≤ (1 - β)⁻¹ := by
        rw [integral_rpow (Or.inl hi), Real.zero_rpow h0.ne', sub_zero,
          show -β + 1 = 1 - β by ring, ← one_div]
        exact div_le_div_of_nonneg_right (Real.rpow_le_one hx hx1 (by linarith)) (by linarith)
  rcases le_total 0 y with hy0 | hy0
  · exact hpos y hy0 (by rwa [abs_of_nonneg hy0] at hy)
  · have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := -y)
      (fun z : ℝ ↦ (δ + |z|) ^ (-β))
    simp only [abs_neg, neg_neg, neg_zero] at hneg
    unfold zeroPrimitive
    rw [intervalIntegral.integral_symm, ← hneg, abs_neg]
    exact hpos (-y) (by linarith) (by rwa [abs_of_nonpos hy0] at hy)

/-- Exact identity before estimating the primitive. Compact support of w' kills
both boundary terms. Only two classical derivatives are used in this step. -/
theorem zeroWeight_identity (hδ : 0 < δ) (β : ℝ) (hs : 2 ≤ s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    (∫ x : ℝ, |deriv w x| ^ (2 * s) / (δ + |w x|) ^ β) =
      -(2 * s - 1) * ∫ x : ℝ, zeroPrimitive δ β (w x) *
        |deriv w x| ^ (2 * s - 2) * deriv (deriv w) x := by
  have ha : 0 < 2 * s - 2 := by linarith
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw₂ : ContDiff ℝ 1 (deriv w) := ContDiff.deriv' (n := 1) hw
  have hG : ContDiff ℝ 1 (zeroPrimitive δ β) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (zeroPrimitive_hasDerivAt hδ β y).differentiableAt, ?_⟩
    rw [funext (fun y ↦ (zeroPrimitive_hasDerivAt hδ β y).deriv)]
    exact ((continuous_const (y := δ)).add continuous_abs).rpow_const
      (fun z ↦ Or.inl (add_pos_of_pos_of_nonneg hδ (abs_nonneg z)).ne')
  let u := fun x ↦ deriv w x * |deriv w x| ^ (2 * s - 2)
  let v := fun x ↦ zeroPrimitive δ β (w x)
  have hu : ContDiff ℝ 1 u := (Real.contDiff_mul_abs_rpow ha).comp hw₂
  have hv : ContDiff ℝ 1 v := hG.comp hw₁
  have hu' (x : ℝ) : deriv u x =
      (2 * s - 1) * |deriv w x| ^ (2 * s - 2) * deriv (deriv w) x := by
    rw [show 2 * s - 1 = 2 * s - 2 + 1 by ring]
    exact ((Real.hasDerivAt_mul_abs_rpow (deriv w x) ha).comp x
      (hw₂.differentiable_one x).hasDerivAt).deriv
  have hv' (x : ℝ) : deriv v x = (δ + |w x|) ^ (-β) * deriv w x :=
    ((zeroPrimitive_hasDerivAt hδ β (w x)).comp x (hw₁.differentiable_one x).hasDerivAt).deriv
  calc
    _ = ∫ x, u x * deriv v x := by
      refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
      dsimp only
      rw [hv', Real.rpow_neg (by positivity), div_eq_mul_inv]
      have e : |deriv w x| ^ (2 * s) =
          |deriv w x| ^ (2 * s - 2) * (deriv w x) ^ 2 := by
        rw [← sq_abs (deriv w x), ← Real.rpow_two,
          ← Real.rpow_add' (abs_nonneg _) (by linarith)]
        ring_nf
      rw [e]
      dsimp [u]
      ring
    _ = -(∫ x, deriv u x * v x) :=
      PDE.Analysis.integral_mul_deriv_eq_neg_deriv_mul_of_compactSupport hu hv
        (show HasCompactSupport u from hc.deriv.mul_right)
    _ = _ := by
      rw [neg_mul, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
      dsimp only
      rw [hu']
      dsimp [v]
      ring

/-- Hölder with the exponents 2s/(2s-2) and s from 5.A3. -/
theorem zeroWeight_holder (hs : 2 ≤ s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    (∫ x : ℝ, |deriv w x| ^ (2 * s - 2) * |deriv (deriv w) x|) ≤
    (∫ x : ℝ, |deriv w x| ^ (2 * s)) ^ ((2 * s - 2) / (2 * s)) *
    (∫ x : ℝ, |deriv (deriv w) x| ^ s) ^ (1 / s) := by
  have ha : 0 < 2 * s - 2 := by linarith
  have hsp : 0 < s := by linarith
  have hpq : Real.HolderConjugate (2 * s / (2 * s - 2)) s := by
    rw [Real.holderConjugate_iff]
    exact ⟨(lt_div_iff₀ ha).2 (by linarith), by field_simp; ring⟩
  have hw₂ : ContDiff ℝ 1 (deriv w) := ContDiff.deriv' (n := 1) hw
  have hpow : Continuous (fun x ↦ |deriv w x| ^ (2 * s - 2)) :=
    hw₂.continuous.abs.rpow_const (fun _ ↦ Or.inr ha.le)
  have hcp : HasCompactSupport (fun x ↦ |deriv w x| ^ (2 * s - 2)) :=
    hc.deriv.comp_left (g := fun y : ℝ ↦ |y| ^ (2 * s - 2))
      (by simp [Real.zero_rpow ha.ne'])
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hpq
    (f := fun x ↦ |deriv w x| ^ (2 * s - 2)) (g := fun x ↦ |deriv (deriv w) x|)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (ae_of_all _ fun x ↦ abs_nonneg _)
    (hpow.memLp_of_hasCompactSupport hcp)
    ((hw₂.continuous_deriv le_rfl).abs.memLp_of_hasCompactSupport hc.deriv.deriv.abs)
  have he (x : ℝ) :
      (|deriv w x| ^ (2 * s - 2)) ^ (2 * s / (2 * s - 2)) = |deriv w x| ^ (2 * s) := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ ha.ne']
  simpa only [he, one_div, inv_div] using hh

/-- Uniform estimate for every δ > 0, before substituting the two interpolation
bounds of 5.A3 (1). The regularization is retained for 5.A5 at s = 3. -/
theorem zeroWeight_uniform (hδ : 0 < δ) (hβ : 0 < β) (hb : β < 1) (hs : 2 ≤ s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (hw1 : ∀ x, |w x| ≤ 1) :
    (∫ x : ℝ, |deriv w x| ^ (2 * s) / (δ + |w x|) ^ β) ≤
    (2 * s - 1) / (1 - β) *
      ((∫ x : ℝ, |deriv w x| ^ (2 * s)) ^ ((2 * s - 2) / (2 * s)) *
        (∫ x : ℝ, |deriv (deriv w) x| ^ s) ^ (1 / s)) := by
  have ha : 0 < 2 * s - 2 := by linarith
  have hp : 0 < 2 * s - 1 := by linarith
  have hb1 : 0 < 1 - β := by linarith
  have hw₂ : ContDiff ℝ 1 (deriv w) := ContDiff.deriv' (n := 1) hw
  let F := fun x ↦ zeroPrimitive δ β (w x) * |deriv w x| ^ (2 * s - 2) *
    deriv (deriv w) x
  let H := fun x ↦ |deriv w x| ^ (2 * s - 2) * |deriv (deriv w) x|
  have hint : Integrable H := by
    exact ((hw₂.continuous.abs.rpow_const (fun _ ↦ Or.inr ha.le)).mul
      (hw₂.continuous_deriv le_rfl).abs).integrable_of_hasCompactSupport hc.deriv.deriv.abs.mul_left
  have hnorm : ‖∫ x, F x‖ ≤ (1 - β)⁻¹ * ∫ x, H x := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm F).trans
      (integral_mono_of_nonneg (ae_of_all _ (fun x ↦ norm_nonneg _))
        (hint.const_mul _) (ae_of_all _ (fun x ↦ ?_)))
    change ‖F x‖ ≤ (1 - β)⁻¹ * H x
    dsimp [F, H]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (zeroPrimitive_abs_le hδ hβ hb (hw1 x)) (by positivity)
  rw [zeroWeight_identity hδ β hs hw hc, neg_mul, ← mul_neg]
  calc
    _ ≤ (2 * s - 1) * ((1 - β)⁻¹ * ∫ x, H x) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (neg_le_abs _).trans (by rwa [Real.norm_eq_abs] at hnorm)
    _ = (2 * s - 1) / (1 - β) * (∫ x, H x) := by rw [div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zeroWeight_holder hs hw hc) (div_pos hp hb1).le

/-- Finiteness for fixed δ is needed before taking the increasing limit. -/
theorem zeroWeight_integrable (hδ : 0 < δ) (β : ℝ) (hs : 2 ≤ s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    Integrable (fun x : ℝ ↦ |deriv w x| ^ (2 * s) / (δ + |w x|) ^ β) := by
  have h2 : 0 < 2 * s := by linarith
  have hw₂ : ContDiff ℝ 1 (deriv w) := ContDiff.deriv' (n := 1) hw
  have hcp : HasCompactSupport (fun x ↦ |deriv w x| ^ (2 * s)) :=
    hc.deriv.comp_left (g := fun y : ℝ ↦ |y| ^ (2 * s))
      (by simp [Real.zero_rpow h2.ne'])
  have hpos (x : ℝ) : 0 < δ + |w x| := add_pos_of_pos_of_nonneg hδ (abs_nonneg _)
  have hpow : Continuous (fun x ↦ |deriv w x| ^ (2 * s)) :=
    hw₂.continuous.abs.rpow_const (fun _ ↦ Or.inr h2.le)
  have hden : Continuous (fun x ↦ (δ + |w x|) ^ β) :=
    ((continuous_const (y := δ)).add hw.continuous.abs).rpow_const
      (fun x ↦ Or.inl (hpos x).ne')
  simp only [div_eq_mul_inv]
  exact (hpow.mul (hden.inv₀ (fun x ↦ (Real.rpow_pos_of_pos (hpos x) β).ne'))).integrable_of_hasCompactSupport
    hcp.mul_right

/-- The singular integral of 5.A3 (2) on the nonzero set. Monotone convergence
is applied to nonnegative extended integrals, yielding finiteness as well as
the estimate. No convention for division by zero is used on this set. -/
theorem zeroWeight_limit (hβ : 0 < β) (hb : β < 1) (hs : 2 ≤ s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (hw1 : ∀ x, |w x| ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ |deriv w x| ^ (2 * s) / |w x| ^ β) {x | w x ≠ 0} ∧
    (∫ x : ℝ in {x | w x ≠ 0}, |deriv w x| ^ (2 * s) / |w x| ^ β) ≤
    (2 * s - 1) / (1 - β) *
      ((∫ x : ℝ, |deriv w x| ^ (2 * s)) ^ ((2 * s - 2) / (2 * s)) *
        (∫ x : ℝ, |deriv (deriv w) x| ^ s) ^ (1 / s)) := by
  let D : Set ℝ := {x | w x ≠ 0}
  have hD : MeasurableSet D := (isOpen_ne_fun hw.continuous continuous_const).measurableSet
  let δn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δn n := by unfold δn; positivity
  let f (n : ℕ) (x : ℝ) := |deriv w x| ^ (2 * s) / (δn n + |w x|) ^ β
  let g (x : ℝ) := |deriv w x| ^ (2 * s) / |w x| ^ β
  let C := (2 * s - 1) / (1 - β) *
      ((∫ x : ℝ, |deriv w x| ^ (2 * s)) ^ ((2 * s - 2) / (2 * s)) *
        (∫ x : ℝ, |deriv (deriv w) x| ^ s) ^ (1 / s))
  have hf (n : ℕ) : Integrable (f n) := zeroWeight_integrable (hδ n) β hs hw hc
  have hnon (n : ℕ) : 0 ≤ᵐ[volume] f n := ae_of_all _ fun x ↦ by
    change 0 ≤ |deriv w x| ^ (2 * s) / (δn n + |w x|) ^ β
    have := hδ n
    positivity
  have hnon' : 0 ≤ᵐ[volume.restrict D] g := ae_of_all _ fun x ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound (n : ℕ) : (∫⁻ x in D, ENNReal.ofReal (f n x)) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n).integrableOn
      (ae_restrict_of_ae (hnon n))]
    apply ENNReal.ofReal_le_ofReal
    exact (setIntegral_le_integral (hf n) (hnon n)).trans
      (zeroWeight_uniform (hδ n) hβ hb hs hw hc hw1)
  have hmono (x : ℝ) : Monotone (fun n ↦ ENNReal.ofReal (f n x)) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have hdecr : δn n ≤ δn m := by
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_left (Nat.cast_le.mpr hmn) _
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (hδ n) (abs_nonneg _)) β)
      (Real.rpow_le_rpow (add_nonneg (hδ n).le (abs_nonneg _))
        (by linarith) hβ.le)
  have hpt : ∀ᵐ x ∂volume.restrict D,
      Tendsto (fun n ↦ ENNReal.ofReal (f n x)) atTop (𝓝 (ENNReal.ofReal (g x))) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    have hx' : 0 < |w x| := abs_pos.mpr hx
    have ht : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha : Tendsto (fun n ↦ δn n + |w x|) atTop (𝓝 |w x|) := by
      simpa only [zero_add] using ht.add_const |w x|
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div
      (ha.rpow_const (Or.inr hβ.le)) (Real.rpow_pos_of_pos hx' β).ne')
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict D) (f := fun n x ↦ ENNReal.ofReal (f n x))
    (F := fun x ↦ ENNReal.ofReal (g x))
    (fun n ↦ (hf n).integrableOn.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (ae_of_all _ hmono) hpt
  have hle : (∫⁻ x in D, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal C :=
    le_of_tendsto hlim (Eventually.of_forall hbound)
  have hw' := hw.continuous_deriv (by norm_num)
  have hgm : Measurable g := (hw'.abs.rpow_const
    (fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * s))).measurable.div
    (hw.continuous.abs.rpow_const (fun _ ↦ Or.inr hβ.le)).measurable
  have hgi : IntegrableOn g D :=
    ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnon').2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  change (∫ x in D, g x) ≤ C
  rw [integral_eq_lintegral_of_nonneg_ae hnon' hgm.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal _ hle
  exact (integral_nonneg_of_ae (hnon 0)).trans (zeroWeight_uniform (hδ 0) hβ hb hs hw hc hw1)

end Strauss.Ten
