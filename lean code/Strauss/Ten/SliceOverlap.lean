module

public import Strauss.Ten.SliceCoord
public import Strauss.Ten.Vendor.PDE.Analysis.Integration.PeriodicAveraging.Periodization

/-! Uniform overlap of all the integer translates of a compactly supported cutoff. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal
open PDE.Analysis.PeriodicAveraging

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] {η : ℝ → E}

theorem finite_line_translates (hc : HasCompactSupport η) :
    ∃ S : Finset ℤ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ j ∉ S, η (x + (j : ℤ)) = 0 := by
  let A : ℝ → Space 1 := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hA : Continuous A :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have h := finite_integer_translates (hc.isCompact.image hA)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hA)
  let B (j : ℤ) : Fin 1 → ℤ := fun _ ↦ j
  have hB : Function.Injective B := fun _ _ he ↦ congrFun he 0
  have he := h.preimage hB.injOn
  refine ⟨he.toFinset, fun x hx j hj ↦ ?_⟩
  by_contra hn
  apply hj
  rw [Set.Finite.mem_toFinset]
  refine ⟨A x, ⟨x, hx, rfl⟩, x + (j : ℝ), subset_tsupport η hn, ?_⟩
  ext i
  rfl

theorem sum_translate_norm_le (hη : Continuous η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, ∑' k : ℤ, ‖η (y - k)‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨S, hS⟩ := finite_line_translates hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hη
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hS0 : 0 ≤ ∑ _ ∈ S, M := Finset.sum_nonneg fun _ _ ↦ hM0
  refine ⟨(∑ _ ∈ S, M) + 1, by positivity, fun y ↦ ?_⟩
  rw [← (Equiv.subLeft ⌊y⌋).tsum_eq (fun k : ℤ ↦ ‖η (y - k)‖ₑ)]
  have he (j : ℤ) : y - (↑((Equiv.subLeft ⌊y⌋) j) : ℝ) = Int.fract y + j := by
    rw [Equiv.subLeft_apply, Int.cast_sub, Int.fract]
    ring
  simp_rw [he]
  rw [tsum_eq_sum (s := S) (fun j hj ↦ by
    rw [hS _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ j hj, eNorm_zero])]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (show (∑ _ ∈ S, M) ≤ (∑ _ ∈ S, M) + 1 by linarith))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hM0)]
  exact Finset.sum_le_sum fun j _ ↦ (ofReal_norm _).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hM (Int.fract y + j)))

theorem overlap_line (hη : Continuous η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞}, 1 ≤ r → ∀ y : ℝ,
      ENNReal.lqNorm r (fun k : ℤ ↦ ‖η (y - k)‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := sum_translate_norm_le hη hc
  exact ⟨C, hC, fun hr y ↦ (ENNReal.lqNorm_le_lqNorm_one hr _).trans (h y)⟩

end Strauss.Ten
