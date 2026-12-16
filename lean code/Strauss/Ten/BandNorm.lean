module

public import Strauss.Ten.BandProduct
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.Lp.Products

/-! Hölder and the exact square identity for complex Schwartz functions in 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def fourthNorm (f : Schwartz10) : ℝ := ‖f.toLp 4‖
def secondNorm (f : Schwartz10) : ℝ := ‖f.toLp 2‖

theorem fourthNorm_nonneg (f : Schwartz10) : 0 ≤ fourthNorm f := norm_nonneg _
theorem secondNorm_nonneg (f : Schwartz10) : 0 ≤ secondNorm f := norm_nonneg _

theorem band_product_le (f g : Schwartz10) :
    secondNorm (schwartzProduct f g) ≤ fourthNorm f * fourthNorm g := by
  unfold secondNorm fourthNorm
  rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp,SchwartzMap.norm_toLp,
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (f.memLp 4 volume).eLpNorm_lt_top.ne
    (g.memLp 4 volume).eLpNorm_lt_top.ne)
  have he : ⇑(schwartzProduct f g) = ⇑f • ⇑g := rfl
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos two_pos

theorem band_product_half (f g : Schwartz10) :
    secondNorm (schwartzProduct f g) ≤ (fourthNorm f ^ 2 + fourthNorm g ^ 2) / 2 := by
  linarith [band_product_le f g,two_mul_le_add_sq (fourthNorm f) (fourthNorm g)]

theorem band_square_eq (f : Schwartz10) :
    secondNorm (schwartzProduct f f) = fourthNorm f ^ 2 := by
  unfold secondNorm fourthNorm
  rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp,← ENNReal.toReal_pow]
  congr 1
  have he : (fun x ↦ ‖schwartzProduct f f x‖) = fun x ↦ ‖f x‖ ^ (2 : ℝ) := by
    funext x
    rw [schwartzProduct_apply,norm_mul,Real.rpow_two,sq]
  rw [← eLpNorm_norm _ (schwartzProduct f f).continuous.aestronglyMeasurable,he,
    eLpNorm_norm_rpow f f.continuous.aestronglyMeasurable two_pos,
    ENNReal.rpow_two,ENNReal.ofReal_ofNat,show (2:ℝ≥0∞) * 2 = 4 by norm_num]

theorem toLp_sum {ι : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] (s : Finset ι) (f : ι → Schwartz10) :
    (∑ i ∈ s, f i).toLp r = ∑ i ∈ s, (f i).toLp r :=
  map_sum (SchwartzMap.toLpCLM ℂ ℂ r (volume : Measure (Space 10))) f s

theorem secondNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Schwartz10) :
    secondNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, secondNorm (f i) := by
  rw [secondNorm,toLp_sum]
  exact norm_sum_le _ _

end Strauss.Ten
