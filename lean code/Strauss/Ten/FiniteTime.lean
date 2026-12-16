module

public import Strauss.Ten.FiniteBound

/-! The truncated Besov quantity on time Lᵖ classes and its two successive bounds in 5.A10. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤) {a : ℝ≥0∞} {μ : Measure ℝ}

theorem finiteBesov_zero (N : ℕ) : finiteBesov σ hr N (0 : SpatialLp n r) = 0 := by
  rw [finiteBesov,map_zero,norm_zero]

theorem finiteBesov_lipschitz (N : ℕ) :
    LipschitzWith ⟨finiteCost n σ N,finiteCost_nonneg _ _ _⟩ (finiteBesov (n := n) σ hr N) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq,dist_eq_norm]
  exact (finiteBesov_sub σ hr N f g).trans (finiteBesov_le σ hr N _)

def finiteTime (N : ℕ) (v : Lp (SpatialLp n r) a μ) : Lp ℝ a μ :=
  (finiteBesov_lipschitz σ hr N).compLp (finiteBesov_zero σ hr N) v

theorem finiteTime_ae (N : ℕ) (v : Lp (SpatialLp n r) a μ) :
    ⇑(finiteTime σ hr N v) =ᵐ[μ] finiteBesov σ hr N ∘ ⇑v :=
  (finiteBesov_lipschitz σ hr N).coeFn_compLp (finiteBesov_zero σ hr N) v

theorem finiteTime_enorm (N : ℕ) (v : Lp (SpatialLp n r) a μ) :
    ‖finiteTime σ hr N v‖ₑ = eLpNorm (fun t ↦ ‖finiteBesov σ hr N (v t)‖ₑ) a μ := by
  rw [Lp.eNorm_def,eLpNorm_congr_ae (finiteTime_ae σ hr N v)]
  exact (eLpNorm_eNorm _
    ((continuous_finiteBesov σ hr N).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))).symm

theorem finiteTime_sub (N : ℕ) (v w : Lp (SpatialLp n r) a μ) :
    ‖finiteTime σ hr N v - finiteTime σ hr N w‖ ≤ ‖finiteTime σ hr N (v-w)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (finiteTime σ hr N v) (finiteTime σ hr N w),
    finiteTime_ae σ hr N v,finiteTime_ae σ hr N w,finiteTime_ae σ hr N (v-w),
    Lp.coeFn_sub v w] with t he hv hw hd hd'
  simp only [he,Pi.sub_apply,hv,hw,hd,Function.comp_apply,hd']
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (finiteBesov_nonneg _ _ _ _)]
  exact finiteBesov_sub σ hr N (v t) (w t)

theorem finiteTime_le (N : ℕ) (v : Lp (SpatialLp n r) a μ) :
    ‖finiteTime σ hr N v‖ ≤ finiteCost n σ N * ‖v‖ :=
  (finiteBesov_lipschitz σ hr N).norm_compLp_le (finiteBesov_zero σ hr N) v

theorem continuous_finiteTime [Fact (1 ≤ a)] (N : ℕ) :
    Continuous (finiteTime σ hr N : Lp (SpatialLp n r) a μ → Lp ℝ a μ) :=
  (finiteBesov_lipschitz σ hr N).continuous_compLp (finiteBesov_zero σ hr N)

end Strauss.Ten
