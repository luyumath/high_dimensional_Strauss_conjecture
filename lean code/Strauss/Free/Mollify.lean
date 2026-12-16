module

public import Strauss.Free.Propagation
public import Strauss.Free.Vendor.PDE.Spaces.Sobolev.Approximation.Mollification.L2Operator
public import Strauss.Free.Vendor.PDE.Spaces.Sobolev.Approximation.Mollification.Congruence
public import Strauss.Free.Vendor.PDE.Spaces.Sobolev.Approximation.Mollification.ScaleDerivative.Profiles

/-! The common mollifier of radius 1/(j+1) in Lemma 2.A1 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open SobolevSpace.Approximation Metric Filter Topology Set
open scoped Pointwise

namespace Strauss.Free
variable {n : ℕ}

abbrev RealL2 (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))

/-- The unscaled standard mollifier is supported in the ball of radius two. -/
def mollifierScale (j : ℕ) : ℝ := (1 / ((j : ℝ) + 1)) / 2

theorem mollifierScale_pos (j : ℕ) : 0 < mollifierScale j := by
  unfold mollifierScale
  positivity

theorem tendsto_mollifierScale : Tendsto mollifierScale atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at ht
  exact ht

theorem mollifier_radius (n j : ℕ) :
    (∫ x, scaled (standardMollifier n) (mollifierScale j) x) = 1 ∧
    Function.support (scaled (standardMollifier n) (mollifierScale j)) ⊆
      closedBall 0 (1 / ((j : ℝ) + 1)) := by
  refine ⟨scaled_integral_one _ (mollifierScale_pos j), ?_⟩
  simpa only [mollifierScale, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    support_scaled_subset_closedBall (standardMollifier n) (mollifierScale_pos j)
      (tsupport_standardMollifier_subset_closedBall n)

def smoothData (u : RealL2 n) (j : ℕ) : Space n → ℝ :=
  mollify (standardMollifier n) (mollifierScale j) (⇑u)

theorem contDiff_smoothData (u : RealL2 n) (j : ℕ) : ContDiff ℝ ∞ (smoothData u j) :=
  mollify_contDiff_of_pos _ (mollifierScale_pos j) _ ((Lp.memLp u).locallyIntegrable (by norm_num))

/-- No assertion about a pointwise-defined support of an arbitrary L² representative is needed. -/
theorem support_smoothData {u : RealL2 n} {R : ℝ}
    (hu : ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0) (j : ℕ) :
    Function.support (smoothData u j) ⊆ closedBall 0 (R + 1 / ((j : ℝ) + 1)) := by
  let g := (closedBall (0 : Space n) R).indicator (⇑u)
  have he : (⇑u) =ᵐ[volume] g := by
    filter_upwards [hu] with x hx
    by_cases h : x ∈ closedBall (0 : Space n) R
    · exact (indicator_of_mem h (⇑u)).symm
    · rw [show g x = 0 from indicator_of_notMem h (⇑u)]
      exact hx (by simpa [mem_closedBall] using h)
  have hg : Function.support g ⊆ closedBall (0 : Space n) R :=
    Function.support_subset_iff'.mpr fun _ hy ↦ indicator_of_notMem hy _
  rw [smoothData, mollify_congr_ae _ _ he]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp
    (support_mollify_subset_closedBall_add_support (standardMollifier n)
      (mollifierScale_pos j) (tsupport_standardMollifier_subset_closedBall n) g hx)
  have hz' : ‖z‖ ≤ R := by simpa [mem_closedBall] using hg hz
  have hy' : ‖y‖ ≤ 1 / ((j : ℝ) + 1) := by
    simpa [mem_closedBall, mollifierScale] using hy
  rw [mem_closedBall, dist_zero_right, add_comm R]
  exact (norm_add_le y z).trans (add_le_add hy' hz')

def compactData {u : RealL2 n} {R : ℝ}
    (hu : ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0) (j : ℕ) : 𝓢(Space n, ℝ) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_smoothData hu j)).toSchwartzMap (contDiff_smoothData u j)

theorem compactData_zero {u : RealL2 n} {R : ℝ}
    (hu : ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0) (j : ℕ) (x : Space n)
    (hx : R + 1 / ((j : ℝ) + 1) < ‖x‖) : compactData hu j x = 0 :=
  Function.support_subset_iff'.mp (support_smoothData hu j) x
    (by simpa [mem_closedBall] using hx)

theorem compactData_toLp {u : RealL2 n} {R : ℝ}
    (hu : ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0) (j : ℕ) :
    (compactData hu j).toLp 2 = mollifierL2CLM (standardMollifier n) (mollifierScale_pos j) u := by
  apply Lp.ext
  exact ((compactData hu j).coeFn_toLp 2).trans
    (PDE.Analysis.convolutionL2CLM_ae_eq _
      (integrable_scaled (standardMollifier n) (mollifierScale_pos j)) u).symm

theorem tendsto_compactData {u : RealL2 n} {R : ℝ}
    (hu : ∀ᵐ x ∂volume, R < ‖x‖ → u x = 0) :
    Tendsto (fun j ↦ (compactData hu j).toLp 2) atTop (𝓝 u) := by
  simp_rw [compactData_toLp]
  exact tendsto_mollifierL2CLM _ _ mollifierScale_pos tendsto_mollifierScale u

end Strauss.Free
