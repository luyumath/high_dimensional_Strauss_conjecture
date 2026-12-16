module

public import Strauss.Ten.Reconstruct
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Cauchy–Schwarz and the exact geometric constant in the positive order embedding. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- The sum of the squared inverse weights has this square root. -/
def embedConst (σ : ℝ) : ℝ := √((1 - (2 : ℝ) ^ (-2 * σ))⁻¹)

theorem embedConst_pos {σ : ℝ} (hs : 0 < σ) : 0 < embedConst σ :=
  Real.sqrt_pos.2 (inv_pos.2 (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))))

theorem embedConst_eq {σ : ℝ} (hs : 0 < σ) :
    embedConst σ = (1 - (2 : ℝ) ^ (-2 * σ)) ^ (-(1 / 2 : ℝ)) := by
  have hh := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2)
    (show -2 * σ < 0 by linarith))
  rw [embedConst, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hh.le]

theorem hasSum_dyadic_inv_sq {σ : ℝ} (hs : 0 < σ) :
    HasSum (fun j : ℕ ↦ dyadic (-σ) j ^ (2 : ℝ)) (embedConst σ ^ (2 : ℝ)) := by
  have hh := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2)
    (show -2 * σ < 0 by linarith)
  simp_rw [Real.rpow_two, embedConst, Real.sq_sqrt (inv_pos.2 (sub_pos.2 hh)).le, dyadic_sq,
    mul_neg, ← neg_mul, Real.rpow_mul_natCast zero_le_two]
  exact hasSum_geometric_of_lt_one (by positivity) hh

abbrev SquareFamily (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ ↦ E) 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : ℝ}

def unweight (σ : ℝ) (v : SquareFamily E) (j : ℕ) : E :=
  (dyadic (-σ) j : ℂ) • v j

theorem norm_unweight (σ : ℝ) (v : SquareFamily E) (j : ℕ) :
    ‖unweight σ v j‖ = dyadic (-σ) j * ‖v j‖ := by
  rw [unweight, norm_smul, Complex.norm_real, Real.norm_of_nonneg (dyadic_pos _ _).le]

theorem summable_norm_unweight_le (hs : 0 < σ) (v : SquareFamily E) :
    Summable (fun j ↦ ‖unweight σ v j‖) ∧
    ∑' j, ‖unweight σ v j‖ ≤ embedConst σ * ‖v‖ := by
  have hv : HasSum (fun j ↦ ‖v j‖ ^ (2 : ℝ)) (‖v‖ ^ (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using lp.hasSum_norm (p := 2) (by norm_num) v
  obtain ⟨C, _, hC, hsum⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    Real.HolderConjugate.two_two (embedConst_pos hs).le (norm_nonneg v)
    (fun i ↦ (dyadic_pos (-σ) i).le) (fun i ↦ norm_nonneg (v i))
    (hasSum_dyadic_inv_sq hs) hv
  simp_rw [norm_unweight]
  exact ⟨hsum.summable, hsum.tsum_eq.trans_le hC⟩

variable [CompleteSpace E]

theorem summable_unweight (hs : 0 < σ) (v : SquareFamily E) : Summable (unweight σ v) :=
  (summable_norm_unweight_le hs v).1.of_norm

/-- Synthesis is continuous on the entire space of weighted sequences. -/
def synthesize (hs : 0 < σ) : SquareFamily E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑' j, unweight σ v j
      map_add' := by
        intro u v
        rw [← (summable_unweight hs u).tsum_add (summable_unweight hs v)]
        exact tsum_congr fun j ↦ smul_add _ _ _
      map_smul' := by
        intro a u
        rw [RingHom.id_apply, ← (summable_unweight hs u).tsum_const_smul a]
        exact tsum_congr fun j ↦ smul_comm _ _ _ }
    (embedConst σ) fun v ↦ (norm_tsum_le_tsum_norm (summable_norm_unweight_le hs v).1).trans
      (summable_norm_unweight_le hs v).2

theorem tendsto_unweight (hs : 0 < σ) (v : SquareFamily E) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, unweight σ v j) atTop (𝓝 (synthesize hs v)) :=
  (summable_unweight hs v).tendsto_sum_tsum_nat

theorem norm_synthesize_le (hs : 0 < σ) (v : SquareFamily E) :
    ‖synthesize hs v‖ ≤ embedConst σ * ‖v‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_unweight_le hs v).1).trans
    (summable_norm_unweight_le hs v).2

end Strauss.Ten
