module

public import Strauss.Ten.FiniteLimit
public import Strauss.Ten.FiniteTime

/-! Fixed-cutoff control and monotone convergence of the time integral for 5.A10. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤) {a : ℝ≥0∞} {μ : Measure ℝ}

theorem finiteTime_le_full (N : ℕ) (v : Lp (SpatialLp n r) a μ) :
    ‖finiteTime σ hr N v‖ₑ ≤ timeBesov σ hr v a μ := by
  rw [finiteTime_enorm]
  simp_rw [finiteBesov_ite]
  exact eLpNorm_lqNorm_ite_le (P := fun j ↦ j ∈ Finset.range (N+1))
    (q := 2) (g := fun j t ↦ ENNReal.ofReal (dyadic σ j) * ‖blockLp hr j (v t)‖ₑ)
    (fun j ↦ aemeasurable_const.mul
      ((blockLp hr j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).eNorm)

theorem timeBesov_integral_iSup (ha : a ≠ 0) (ht : a ≠ ⊤)
    (v : Lp (SpatialLp n r) a μ) :
    (∫⁻ t, lpBesov σ hr (v t) ^ a.toReal ∂μ) = ⨆ N, ‖finiteTime σ hr N v‖ₑ ^ a.toReal := by
  have hp := ENNReal.toReal_pos ha ht
  have hm (N : ℕ) : AEMeasurable (fun t ↦ ‖finiteBesov σ hr N (v t)‖ₑ) μ :=
    ((continuous_finiteBesov σ hr N).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).eNorm
  simp_rw [lpBesov_iSup,ENNReal.iSup_rpow_of_pos hp]
  rw [lintegral_iSup' (f := fun N t ↦ ‖finiteBesov σ hr N (v t)‖ₑ ^ a.toReal)
    (fun N ↦ (hm N).pow_const _) (.of_forall fun t M N h ↦
      ENNReal.rpow_le_rpow (finiteBesov_mono σ hr (v t) h) hp.le)]
  exact iSup_congr fun N ↦ by rw [finiteTime_enorm,eLpNorm_rpow_eq_lintegral ha ht (hm N)]

theorem timeBesov_le_of_finiteTime (ha : a ≠ 0) (ht : a ≠ ⊤)
    {v : Lp (SpatialLp n r) a μ} {M : ℝ≥0∞} (hv : ∀ N, ‖finiteTime σ hr N v‖ₑ ≤ M) :
    timeBesov σ hr v a μ ≤ M := by
  have hp := ENNReal.toReal_pos ha ht
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  rw [timeBesov,eLpNorm_rpow_eq_lintegral ha ht
    (aemeasurable_lpBesov σ hr (Lp.aestronglyMeasurable v)),timeBesov_integral_iSup σ hr ha ht]
  exact iSup_le fun N ↦ ENNReal.rpow_le_rpow (hv N) hp.le

end Strauss.Ten
