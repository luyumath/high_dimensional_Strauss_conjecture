module

public import Strauss.Ten.ShortTime

/-! Finite induction using tᵢ = iT/N and closed subintervals. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {T ℓ : ℝ}

def gridTime (T : ℝ) (N i : ℕ) := (i:ℝ) * T / N

theorem exists_time_grid (hT : 0 < T) (hl : 0 < ℓ) :
    ∃ N : ℕ, T / ℓ < N ∧ gridTime T N 0 = 0 ∧ gridTime T N N = T ∧
      ∀ i : ℕ, i < N → 0 ≤ gridTime T N i ∧ gridTime T N i ≤ gridTime T N (i+1) ∧
        gridTime T N (i+1) ≤ T ∧ gridTime T N (i+1) - gridTime T N i < ℓ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (T / ℓ)
  have hn := (div_pos hT hl).trans hN
  have hstep : T / N < ℓ := by
    rw [div_lt_iff₀ hn,mul_comm]
    exact (div_lt_iff₀ hl).mp hN
  refine ⟨N,hN,by simp [gridTime],?_,fun i hi ↦ ?_⟩
  · unfold gridTime
    field_simp
  have he : gridTime T N (i+1) - gridTime T N i = T / N := by
    simp only [gridTime,Nat.cast_add,Nat.cast_one]
    ring
  have hle : (↑(i+1) : ℝ) ≤ N := Nat.cast_le.mpr hi
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT.le) hn.le,
    sub_nonneg.mp (he.symm ▸ (div_pos hT hn).le),?_,he.trans_lt hstep⟩
  rw [gridTime,div_le_iff₀ hn,mul_comm T]
  exact mul_le_mul_of_nonneg_right hle hT.le

theorem time_grid_induction {X : Type*} {v w : ℝ → X}
    (hT : 0 < T) (hl : 0 < ℓ)
    (step : ∀ a b : ℝ, 0 ≤ a → b ≤ T → b-a < ℓ →
      v =ᵐ[volume.restrict (Ico 0 a)] w → v =ᵐ[closedTime a b] w) :
    v =ᵐ[closedTime 0 T] w := by
  obtain ⟨N,_,hzero,hend,hs⟩ := exists_time_grid hT hl
  have hall (i : ℕ) (hi : i ≤ N) : v =ᵐ[closedTime 0 (gridTime T N i)] w := by
    induction i with
    | zero => simp [hzero,closedTime,EventuallyEq]
    | succ i ih =>
      obtain ⟨ha,hab,hb,hd⟩ := hs i hi
      have hx := ih (Nat.le_of_succ_le hi)
      have hpast : v =ᵐ[volume.restrict (Ico 0 (gridTime T N i))] w :=
        (ae_mono (Measure.restrict_mono Ico_subset_Icc_self le_rfl)) hx
      have hy := step _ _ ha hb hd hpast
      rw [closedTime,← Icc_union_Icc_eq_Icc ha hab]
      exact (ae_restrict_union_iff _ _ (fun t ↦ v t = w t)).mpr ⟨hx,hy⟩
  simpa only [hend] using hall N le_rfl

end Strauss.Ten
