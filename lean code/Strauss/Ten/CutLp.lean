module

public import Strauss.Ten.CutJet
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Norm
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! The Lᵣ terms of the cutoff Leibniz expansion. Each derivative on the cutoff contributes a full inverse radius. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {l : ℕ}

theorem norm_cutJet_le (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (x : Space n) :
    ‖cutJet R l ψ x‖ ≤ ((R:ℝ)+1)⁻¹ ^ l * SchwartzMap.seminorm ℂ 0 0 ψ := by
  rw [cutJet, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ _ _) (by positivity)

omit [Fact (1 ≤ r)] in
theorem cutJet_memLp (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) :
    MemLp (fun x ↦ cutJet R l ψ x * g x) r volume := by
  refine ((Lp.memLp g).norm.const_mul (((R:ℝ)+1)⁻¹ ^ l *
    SchwartzMap.seminorm ℂ 0 0 ψ)).mono' ?_ ?_
  · exact (cutJet_temperate R l ψ).1.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  · exact ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_cutJet_le _ _ _ _) (norm_nonneg _)

def cutLp (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) : SpatialLp n r :=
  (cutJet_memLp R l ψ g).toLp _

omit [Fact (1 ≤ r)] in
theorem cutLp_ae (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) :
    cutLp R l ψ g =ᵐ[volume] fun x ↦ cutJet R l ψ x * g x :=
  (cutJet_memLp R l ψ g).coeFn_toLp

theorem cutDistrib_lp (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) :
    cutDistrib R l ψ (g : 𝓢'(Space n, ℂ)) = (cutLp R l ψ g : 𝓢'(Space n, ℂ)) :=
  Rd.smulLeftCLM_toTemperedDistribution_eq (cutJet_temperate R l ψ) g (cutJet_memLp R l ψ g)

omit [Fact (1 ≤ r)] in
theorem norm_cutLp_le (R l : ℕ) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) :
    ‖cutLp R l ψ g‖ ≤ ((R:ℝ)+1)⁻¹ ^ l * SchwartzMap.seminorm ℂ 0 0 ψ * ‖g‖ :=
  Lp.norm_le_mul_norm_of_ae_eq_smul (ψ := cutJet R l ψ)
    (ae_of_all _ (norm_cutJet_le R l ψ)) (cutLp_ae R l ψ g)

theorem tendsto_radius : Tendsto (fun R : ℕ ↦ (R:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem tendsto_cutLp_pos (hl : l ≠ 0) (ψ : 𝓢(Space n, ℂ)) (g : SpatialLp n r) :
    Tendsto (fun R ↦ cutLp R l ψ g) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun R ↦ norm_cutLp_le R l ψ g) ?_
  have h := (((tendsto_inv_atTop_zero.comp tendsto_radius).pow l).mul_const
    (SchwartzMap.seminorm ℂ 0 0 ψ)).mul_const ‖g‖
  simpa only [Function.comp_def, zero_pow hl, zero_mul] using h

theorem norm_zeta_le (x : Space n) : ‖zeta x‖ ≤ 1 := by
  let b : ContDiffBump (0 : Space n) := ⟨1,2,one_pos,one_lt_two⟩
  change ‖(b x : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
  exact b.le_one

theorem cutJet_eventually (x : Space n) : ∀ᶠ R in atTop, cutJet R 0 zeta x = 1 := by
  filter_upwards [tendsto_radius.eventually (eventually_ge_atTop ‖x‖)] with R hR
  rw [cutJet, pow_zero, one_smul]
  apply zeta_one
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  exact hR

theorem tendsto_cutLp_zero (ht : r ≠ ⊤) (g : SpatialLp n r) :
    Tendsto (fun R ↦ cutLp R 0 zeta g) atTop (𝓝 g) := by
  refine TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le ht
    (fun R ↦ cutJet_memLp R 0 zeta g) (u := ⇑g) EventuallyEq.rfl ?_ ?_
  · refine fun R ↦ ae_of_all _ fun x ↦ ?_
    rw [norm_mul, cutJet, pow_zero, one_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_zeta_le _)
  · refine ae_of_all _ fun x ↦ tendsto_nhds_of_eventually_eq ?_
    filter_upwards [cutJet_eventually x] with R hR
    rw [hR, one_mul]

end Strauss.Ten
