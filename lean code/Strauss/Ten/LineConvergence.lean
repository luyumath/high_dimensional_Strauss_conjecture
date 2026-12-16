module

public import Strauss.Ten.LineEmbedding

/-! Convergence in L∞ and convergence of the absolute powers in L². -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s p : ℝ} {w v : ℝ → ℝ}

theorem lineMax_ae (ht : MemLp w ⊤ volume) : ∀ᵐ x ∂volume, |w x| ≤ lineMax w := by
  filter_upwards [ae_le_lpNorm_exponent_top ht] with x hx
  rwa [Real.norm_eq_abs] at hx

theorem lineMax_sub_le (hv : MemLp v ⊤ volume) (hw : MemLp w ⊤ volume) :
    |lineMax v - lineMax w| ≤ lineMax (v-w) := by
  change |lpNorm v ⊤ volume - lpNorm w ⊤ volume| ≤ lpNorm (v-w) ⊤ volume
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := v) hw le_top
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub (f := w) hv le_top
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem tendsto_lineMax_sub {u : ℕ → ℝ → ℝ} (hs : 1/2 < s)
    (hu : ∀ j, MemLp (u j) 2 volume) (hw : MemLp w 2 volume)
    (hu' : ∀ j, MemHs s (complexL2 (hu j))) (hw' : MemHs s (complexL2 hw))
    (ht : Tendsto (fun j ↦ hsNorm s (complexL2 (hu j) - complexL2 hw)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ lineMax (u j - w)) atTop (𝓝 0) := by
  have h := ht.const_mul (lineEmbeddingConst s)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ lineMax_nonneg _) (fun j ↦ ?_) h
  have hm : MemHs s (complexL2 ((hu j).sub hw)) := by
    rw [complexL2_sub (hu j) hw]
    exact memHs_sub (hu' j) hw'
  have he := (line_embedding hs ((hu j).sub hw) hm).2
  rwa [complexL2_sub (hu j) hw] at he

theorem tendsto_lineMax {u : ℕ → ℝ → ℝ} (hu : ∀ j, MemLp (u j) ⊤ volume)
    (hw : MemLp w ⊤ volume) (ht : Tendsto (fun j ↦ lineMax (u j - w)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ lineMax (u j)) atTop (𝓝 (lineMax w)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) ht
  rw [Real.dist_eq]
  exact lineMax_sub_le (hu j) hw

theorem line_power_memLp (hp : 1 < p) (hw : MemLp w 2 volume) (ht : MemLp w ⊤ volume) :
    MemLp (absPower p ∘ w) 2 volume := by
  have hp₀ := zero_lt_one.trans hp
  have hn := lineMax_nonneg w
  refine (hw.const_mul (p * lineMax w^(p-1))).mono
    ((continuous_absPower hp₀.le).comp_aestronglyMeasurable hw.aestronglyMeasurable) ?_
  filter_upwards [lineMax_ae ht] with x hx
  have he := absPower_lipschitz hp.le hx (b := 0) (by simpa using hn)
  rw [absPower_zero hp₀, sub_zero, sub_zero] at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ p * lineMax w^(p-1))]
  exact he

theorem line_power_norm_sub_le (hp : 1 < p) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (ht : MemLp v ⊤ volume) (ht' : MemLp w ⊤ volume)
    {M : ℝ} (ha : lineMax v ≤ M) (hb : lineMax w ≤ M) :
    ‖complexL2 (line_power_memLp hp hv ht) - complexL2 (line_power_memLp hp hw ht')‖ ≤
      p * M^(p-1) * ‖complexL2 hv - complexL2 hw‖ := by
  rw [← complexL2_sub, ← complexL2_sub]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [complexL2_ae ((line_power_memLp hp hv ht).sub (line_power_memLp hp hw ht')),
    complexL2_ae (hv.sub hw), lineMax_ae ht, lineMax_ae ht'] with x he he' hx hy
  rw [he, he', Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Pi.sub_apply, Pi.sub_apply]
  exact absPower_lipschitz hp.le (hx.trans ha) (hy.trans hb)

theorem tendsto_line_power {u : ℕ → ℝ → ℝ} (hp : 1 < p)
    (hu : ∀ j, MemLp (u j) 2 volume) (hw : MemLp w 2 volume)
    (hu' : ∀ j, MemLp (u j) ⊤ volume) (hw' : MemLp w ⊤ volume)
    (h₂ : Tendsto (fun j ↦ complexL2 (hu j)) atTop (𝓝 (complexL2 hw)))
    (htop : Tendsto (fun j ↦ lineMax (u j)) atTop (𝓝 (lineMax w))) :
    Tendsto (fun j ↦ complexL2 (line_power_memLp hp (hu j) (hu' j))) atTop
      (𝓝 (complexL2 (line_power_memLp hp hw hw'))) := by
  let M := lineMax w + 1
  have hm : lineMax w < M := by unfold M; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero] at h₂ ⊢
  have h := h₂.const_mul (p * M^(p-1))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [htop.eventually_le_const hm] with j hj
  exact line_power_norm_sub_le hp (hu j) hw (hu' j) hw' hj hm.le

end Strauss.Ten
