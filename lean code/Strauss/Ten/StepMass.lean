module

public import Strauss.Ten.PowerLarge

/-! Lemma 5.A5(1,2). Squared step integrals, with the strict conditions at zero and infinity. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {f g : ℝ → ℝ} {D : Set ℝ} {s R q c a : ℝ}

def stepMass (s : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ h in D, ENNReal.ofReal (f h ^ 2 / h^(1+2*s))

theorem stepMass_split (s : ℝ) (f : ℝ → ℝ) (hR : 0 ≤ R) :
    stepMass s (Ioi 0) f = stepMass s (Ioo 0 R) f + stepMass s (Ioi R) f := by
  unfold stepMass
  rw [← Ioc_union_Ioi_eq_Ioi hR, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    restrict_Ioo_eq_restrict_Ioc]

theorem stepMass_mono (s : ℝ) (hD : MeasurableSet D) (hd : D ⊆ Ioi 0)
    (hle : ∀ h ∈ D, |f h| ≤ g h) : stepMass s D f ≤ stepMass s D g := by
  apply setLIntegral_mono' hD
  intro h hh
  have hpos : 0 < h := hd hh
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr ((hle h hh).trans (le_abs_self _)))
    (Real.rpow_nonneg hpos.le _)

theorem stepMass_mul (s c : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    stepMass s D (fun h ↦ c * f h) = ENNReal.ofReal (c^2) * stepMass s D f := by
  unfold stepMass
  simp_rw [mul_pow, mul_div_assoc, ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem stepMass_monomial (hD : MeasurableSet D) (hd : D ⊆ Ioi 0) (hc : 0 ≤ c)
    (he : ∀ h ∈ D, f h ^ 2 = c * h^q) (s : ℝ) :
    stepMass s D f = ENNReal.ofReal c * ∫⁻ h in D, ENNReal.ofReal (h^(q-1-2*s)) := by
  rw [stepMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hD] with h hh
  have hp : 0 < h := hd hh
  rw [he h hh, mul_div_assoc, ← Real.rpow_sub hp, ENNReal.ofReal_mul hc,
    show q-(1+2*s) = q-1-2*s by ring]

theorem stepMass_low (hR : 0 < R) (hc : 0 ≤ c) (hq : 2*s < q)
    (he : ∀ h ∈ Ioo 0 R, f h ^ 2 = c * h^q) :
    stepMass s (Ioo 0 R) f = ENNReal.ofReal (c * R^(q-2*s) / (q-2*s)) := by
  rw [stepMass_monomial measurableSet_Ioo Ioo_subset_Ioi_self hc he,
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < q-1-2*s) hR.le,
    show q-1-2*s+1 = q-2*s by ring, ← ENNReal.ofReal_mul hc, mul_div_assoc]

theorem stepMass_high (hR : 0 < R) (hc : 0 ≤ c) (hq : q < 2*s)
    (he : ∀ h ∈ Ioi R, f h ^ 2 = c * h^q) :
    stepMass s (Ioi R) f = ENNReal.ofReal (c * R^(q-2*s) / (2*s-q)) := by
  rw [stepMass_monomial measurableSet_Ioi (Ioi_subset_Ioi hR.le) hc he,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : q-1-2*s < -1) hR,
    show q-1-2*s+1 = q-2*s by ring, ← ENNReal.ofReal_mul hc, mul_div_assoc,
    neg_div, ← div_neg, neg_sub]

theorem sq_rpow_eq (ha : 0 ≤ a) (q : ℝ) : (a^q)^2 = a^(2*q) := by
  rw [← Real.rpow_mul_natCast ha, Nat.cast_ofNat, mul_comm q]

theorem stepMass_constant (hR : 0 < R) (hs : 0 < s) (ha : 0 ≤ a) (q : ℝ) :
    stepMass s (Ioi R) (fun _ ↦ a^q) = ENNReal.ofReal (a^(2*q) * R^(-(2*s)) / (2*s)) := by
  have he : ∀ h ∈ Ioi R, (a^q)^2 = a^(2*q) * h^(0:ℝ) :=
    fun h _ ↦ by rw [sq_rpow_eq ha, Real.rpow_zero, mul_one]
  rw [stepMass_high hR (Real.rpow_nonneg ha (2*q)) (by linarith : 0 < 2*s) he,
    zero_sub, sub_zero]

end Strauss.Ten
