module

public import Strauss.Ten.CurveSteps
public import Strauss.Ten.WaveCast
public import Strauss.Free.Vendor.ApproximationSpaces.Sequences.Lq

/-! Finite telescoping bounds and monotone convergence of the increment series in §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

theorem curve_geometric (k N : ℕ) :
    ∑ j ∈ Finset.range N, ((1/2:ℝ)^(k+j+1) + (1/2:ℝ)^(k+j)) ≤ 3*(1/2:ℝ)^k := by
  calc
    _ = ∑ j ∈ Finset.range N, (3*(1/2:ℝ)^(k+j) - 3*(1/2:ℝ)^(k+(j+1))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.add_assoc,pow_succ]
      ring
    _ = 3*(1/2:ℝ)^k - 3*(1/2:ℝ)^(k+N) :=
      Finset.sum_range_sub' (fun j ↦ 3*(1/2:ℝ)^(k+j)) N
    _ ≤ _ := sub_le_self _ (by positivity)

variable {n k : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {f : ℕ → Space n → ℝ} {w : Space n → ℝ}

def curveDiff (f : ℕ → Space n → ℝ) (k j : ℕ) (x : Space n) :=
  ‖f (k+j+1) x - f (k+j) x‖ₑ

theorem curve_diff_bound (hc : ∀ i ≥ k, eLpNorm (f i - w) r volume ≤ ENNReal.ofReal ((1/2:ℝ)^i)) (N : ℕ) :
    ∑ j ∈ Finset.range N, eLpNorm (curveDiff f k j) r volume ≤
      ENNReal.ofReal (3*(1/2:ℝ)^k) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (curve_geometric k N))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply Finset.sum_le_sum
  intro j _
  have h := (eLpNorm_sub_le (μ := volume) (f := f (k+j+1)-w) (g := f (k+j)-w)
    (Fact.out : 1 ≤ r)).trans (add_le_add (hc _ (by omega)) (hc _ (by omega)))
  rw [sub_sub_sub_cancel_right,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne
  exact (eLpNorm_eNorm _ hm).trans_le h

theorem curve_partial_bound (hc : ∀ i ≥ k, eLpNorm (f i - w) r volume ≤ ENNReal.ofReal ((1/2:ℝ)^i)) (N : ℕ) :
    eLpNorm (∑ j ∈ Finset.range N, curveDiff f k j) r volume ≤
      ENNReal.ofReal (3*(1/2:ℝ)^k) :=
  (eLpNorm_sum_le Fact.out).trans (curve_diff_bound hc N)

theorem curve_tail_bound (hc : ∀ i ≥ k, eLpNorm (f i - w) r volume ≤ ENNReal.ofReal ((1/2:ℝ)^i)) :
    eLpNorm (fun x ↦ ∑' j, curveDiff f k j x) r volume ≤ ENNReal.ofReal (3*(1/2:ℝ)^k) := by
  refine (eLpNorm_tsum_le (g := curveDiff f k) Fact.out).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (curve_diff_bound hc)

theorem curve_summable (hc : ∀ i ≥ k, eLpNorm (f i - w) r volume ≤ ENNReal.ofReal ((1/2:ℝ)^i)) :
    ∀ᵐ x ∂volume, Summable (fun j : ℕ ↦ ‖f (k+j+1) x - f (k+j) x‖) := by
  have h := TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le Fact.out).ne'
    ((curve_tail_bound hc).trans_lt ENNReal.ofReal_lt_top).ne
  exact h.mono (fun _ hx ↦ tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne)

end Strauss.Ten
