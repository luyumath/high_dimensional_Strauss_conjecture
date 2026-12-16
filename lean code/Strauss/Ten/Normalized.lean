module

public import Strauss.Ten.HsFatou

/-! Integer orders two and three and the normalized smooth form of Lemma 5.A5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s : ℝ} {k : ℕ}

theorem scalar_integer (hk : 2 ≤ k) (hk' : k < 4) (hp : 1 < p) (hkp : (k:ℝ) < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      MemHs k (linePower (zero_lt_one.trans hp) hw hc) ∧
      eHsSq k (linePower (zero_lt_one.trans hp) hw hc) ≤
        ENNReal.ofReal C * eHsSq k ((lineData hw hc).toLp 2) := by
  obtain ⟨C,hC,h⟩ := regPower_sobolev hp hk hk' hkp
  refine ⟨C,hC,fun {w} hw hc ht ↦ ?_⟩
  have hf := (eHsSq_lt_top_iff k _).mpr (lineNormSq_spec (Nat.cast_nonneg k) hw hc).1
  exact memHs_of_uniform_eHsSq k (tendsto_regDatum hp hw hc ht)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
    (fun j ↦ h hw hc ht (mollifierScale_pos j) (mollifierScale_lt_one j))

theorem scalar_normalized (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 →
      MemHs s (linePower (zero_lt_one.trans hp) hw hc) ∧
      eHsSq s (linePower (zero_lt_one.trans hp) hw hc) ≤
        ENNReal.ofReal C * eHsSq s ((lineData hw hc).toLp 2) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa only [Nat.cast_ofNat] using scalar_integer (k := 2) le_rfl (by decide) hp
      (by simpa only [Nat.cast_ofNat] using hsp)
  by_cases h : s = 3
  · subst s
    simpa only [Nat.cast_ofNat] using scalar_integer (k := 3) (by decide) (by decide) hp
      (by simpa only [Nat.cast_ofNat] using hsp)
  exact scalar_fractional hs hs' h hp hsp

end Strauss.Ten
