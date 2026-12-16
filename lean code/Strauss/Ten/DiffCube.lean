module

public import Strauss.Ten.SmoothDecay
public import Strauss.Free.Vendor.FunctionSpaces.Rd.Approximation.BandInverse

/-! Fourth differences as iterated integrals and the Lᵣ estimate before Bernstein. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fwdDiff_segment (h : ℝ) (e : V) (G : 𝓢(V, ℂ)) (x : V) :
    fwdDiff (h • e) (⇑G) x =
      ∫ t in (0 : ℝ)..h, (∂_{e} G : 𝓢(V, ℂ)) (x + t • e) := by
  rw [Rd.fwdDiff_schwartz_eq_integral, LineDeriv.lineDerivOp_left_smul]
  simp only [smul_apply, smul_smul, intervalIntegral.integral_smul]
  simpa only [zero_mul, one_mul] using intervalIntegral.smul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (fun t ↦ (∂_{e} G : 𝓢(V, ℂ)) (x + t • e)) h

theorem higherDiff_schwartz_succ (h : V) (k : ℕ) (G : 𝓢(V, ℂ)) :
    Rd.higherDiff (k+1) h (⇑G) = Rd.higherDiff k h (⇑(Rd.fwdDiffSchwartz h G)) := by
  rw [Rd.higherDiff_def, Rd.higherDiff_def, Function.iterate_succ_apply, Rd.coe_fwdDiffSchwartz]

theorem higherDiff_segment (h : ℝ) (e : V) (k : ℕ) (G : 𝓢(V, ℂ)) (x : V) :
    Rd.higherDiff (k+1) (h • e) (⇑G) x =
      ∫ t in (0 : ℝ)..h, Rd.higherDiff k (h • e) (⇑(∂_{e} G : 𝓢(V, ℂ))) (x + t • e) := by
  induction k generalizing G with
  | zero => exact fwdDiff_segment h e G x
  | succ k ih =>
    rw [higherDiff_schwartz_succ, ih, Rd.lineDerivOp_fwdDiffSchwartz,
      ← higherDiff_schwartz_succ]

theorem fourthDiff_cube (h : ℝ) (e : V) (G : 𝓢(V, ℂ)) (x : V) :
    Rd.higherDiff 4 (h • e) (⇑G) x =
      ∫ t₁ in (0 : ℝ)..h, ∫ t₂ in (0 : ℝ)..h, ∫ t₃ in (0 : ℝ)..h, ∫ t₄ in (0 : ℝ)..h,
        (∂^{fun _ : Fin 4 ↦ e} G : 𝓢(V, ℂ))
          (x + t₁ • e + t₂ • e + t₃ • e + t₄ • e) := by
  simp_rw [higherDiff_segment h e 3, higherDiff_segment h e 2,
    higherDiff_segment h e 1, higherDiff_segment h e 0]
  rfl

theorem iterated_fwd_comm (v e : V) (k : ℕ) (G : 𝓢(V, ℂ)) :
    ∂^{fun _ : Fin k ↦ e} (Rd.fwdDiffSchwartz v G) =
      Rd.fwdDiffSchwartz v (∂^{fun _ : Fin k ↦ e} G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left]
    exact (congrArg _ ih).trans (Rd.lineDerivOp_fwdDiffSchwartz e v _)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem eLpNorm_fwd_schwartz (ht : r ≠ ⊤) (h : ℝ) (e : V) (G : 𝓢(V, ℂ)) :
    eLpNorm (fwdDiff (h • e) (⇑G)) r volume ≤
      ‖h‖ₑ * eLpNorm (∂_{e} G : 𝓢(V, ℂ)) r volume := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp : 1 ≤ r.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ht (Fact.out : 1 ≤ r)
  have hm : AEStronglyMeasurable (fwdDiff (h • e) (⇑G)) volume := by
    rw [← Rd.coe_fwdDiffSchwartz]
    exact (SchwartzMap.continuous _).aestronglyMeasurable
  have he : (⇑(∂_{h • e} G : 𝓢(V, ℂ))) = h • (⇑(∂_{e} G : 𝓢(V, ℂ))) := by
    rw [LineDeriv.lineDerivOp_left_smul]
    rfl
  rw [← eLpNorm_const_smul, ← he]
  refine eLpNorm_le_of_lintegral_le hm hr0 ht ?_
  rw [eLpNorm_rpow_eq (SchwartzMap.continuous _).aestronglyMeasurable hr0 ht]
  exact Rd.lintegral_enorm_fwdDiff_rpow_le hp _ _

theorem eLpNorm_higher_schwartz (ht : r ≠ ⊤) (h : ℝ) (e : V) (k : ℕ) (G : 𝓢(V, ℂ)) :
    eLpNorm (Rd.higherDiff k (h • e) (⇑G)) r volume ≤
      ‖h‖ₑ ^ k * eLpNorm (∂^{fun _ : Fin k ↦ e} G : 𝓢(V, ℂ)) r volume := by
  induction k generalizing G with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    rw [higherDiff_schwartz_succ, pow_succ, mul_assoc]
    refine (ih _).trans ?_
    rw [iterated_fwd_comm, Rd.coe_fwdDiffSchwartz]
    exact mul_le_mul_right (eLpNorm_fwd_schwartz ht h e _) _

end Strauss.Ten
