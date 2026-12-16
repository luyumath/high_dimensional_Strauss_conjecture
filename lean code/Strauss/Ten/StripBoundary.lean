module

public import Strauss.Ten.StripLine
public import Strauss.Ten.StripExp

/-! Two boundary estimates for normalized finite rows and a normalized dual test in 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



variable {r q t b : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [Fact (1 ≤ t)] [Fact (1 ≤ b)]
  {s : Finset ℤ} {c : ℤ → ℝ} {f : ℤ → BandSimple} {g : BandSimple}

theorem stripInputs_size (ht : t ≠ ⊤) (c : ℤ → ℝ) (hf : ∀ j ∈ s, ‖simpleLp ht (f j)‖ = 1) :
    bandSize s (stripInputs ht c f) = bandSize s c := by
  unfold bandSize
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [stripInputs,norm_smul,Complex.norm_real,hf j hj,mul_one]

theorem bandAnalytic_boundary [r.HolderConjugate q] [t.HolderConjugate b] (hr : r ≠ ⊤)
    (hq : q ≠ ⊤) (ht : t ≠ ⊤) (hb : b ≠ ⊤) (c : ℤ → ℝ)
    (hf : ∀ j ∈ s, ‖simpleLp hr (f j)‖ = 1) (hg : ‖simpleLp hq g‖ = 1)
    (hbound : ∀ y : ℤ → SpatialLp 10 t, ‖bandSum ht s y‖ ≤ bandConstant * bandSize s y)
    {z : ℂ} (hz : (stripD z).re = t.toReal⁻¹) :
    ‖bandAnalytic s c f g (bandTheta r.toReal) (-r.toReal / 4) (q.toReal / 4) z‖ ≤
      bandConstant * bandSize s c := by
  rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp [bandAnalytic,bandPair,bandSize]
  have hu (k : ℤ) (hk : k ∈ s) := (stripPower_lines hr hq ht hb hz (hf k hk) hg).1
  have hv := (stripPower_lines hr hq ht hb hz (hf j hj) hg).2
  unfold bandAnalytic
  refine (bandPair_bound ht hb _ _ _ _).trans ?_
  rw [hv,mul_one]
  exact (hbound _).trans_eq (congrArg (bandConstant * ·) (stripInputs_size ht c hu))

theorem bandPair_unit [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤)
    (h₂ : 2 < r.toReal) (h₄ : r.toReal < 4) (c : ℤ → ℝ)
    (hf : ∀ j ∈ s, ‖simpleLp hr (f j)‖ = 1) (hg : ‖simpleLp hq g‖ = 1) :
    ‖bandPair s c f g‖ ≤ bandConstant * bandSize s c := by
  refine band_three_lines s c f g (bandTheta r.toReal) (-r.toReal / 4) (q.toReal / 4)
    (bandTheta_mem h₂ h₄) (mul_nonneg bandConstant_pos.le (Real.sqrt_nonneg _)) ?_ ?_
  · intro z hz
    refine bandAnalytic_boundary (t := 2) (b := 2) hr hq ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top c hf hg (band_two_endpoint s) ?_
    norm_num [stripD_re,hz]
  · intro z hz
    have hq4 : (4 : ℝ≥0∞).conjExponent ≠ ⊤ :=
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ 4).mpr (by norm_num)).ne
    refine bandAnalytic_boundary (t := 4) hr hq ENNReal.ofNat_ne_top
      hq4 c hf hg (band_four s) ?_
    norm_num [stripD_re,hz]

end Strauss.Ten
