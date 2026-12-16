module

public import Strauss.Ten.PowerCont
public import Strauss.Ten.PowerReal
public import Strauss.Ten.HsLiminf

/-! Lemma 5.3 in the range of Lemma 5.A5. The constant is chosen before the data. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s γ : ℝ} {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]

theorem tendsto_besov_product (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤) {v : SpatialLp n r₀} {u : SpatialLp n r₁}
    (hv : lpBesov s ht v < ⊤) (hu : lpBesov γ ht' u < ⊤) {w : ℕ → 𝓢(Space n, ℂ)}
    (hw : Tendsto (fun i ↦ lpBesov s ht (v - (w i).toLp r₀ volume)) atTop (𝓝 0))
    (hz : Tendsto (fun i ↦ lpBesov γ ht' (u - (w i).toLp r₁ volume)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ C * (smoothBesov γ r₁ (w i) ^ (p-1) * smoothBesov s r₀ (w i)))
      atTop (𝓝 (C * (lpBesov γ ht' u ^ (p-1) * lpBesov s ht v))) := by
  have h := ((ENNReal.continuous_rpow_const (y := p-1)).tendsto _).comp
    (tendsto_smoothBesov ht' hz)
  exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul h (Or.inr hv.ne)
    (tendsto_smoothBesov ht hw)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) hu.ne))) (Or.inr hC)

/-- No smoothness or compact support is required of the input. The two representatives
belong to the same tempered distribution. -/
theorem power_besov (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hγ : r₁.toReal⁻¹ < γ) (hγ' : γ < 4) (hs : 2 ≤ s) (hs' : s < 4) (hsp : s < p+1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : SpatialLp (n+1) r₀) (u : SpatialLp (n+1) r₁),
      AEReal (⇑v) → (v : 𝓢'(Space (n+1), ℂ)) = (u : 𝓢'(Space (n+1), ℂ)) →
      lpBesov s ht v < ⊤ → lpBesov γ ht' u < ⊤ →
      ∃ hm : MemLp (powerValue p ∘ ⇑v) 2 volume, MemHs s (hm.toLp _) ∧
        eHsNorm s (hm.toLp _) ≤ C * (lpBesov γ ht' u ^ (p-1) * lpBesov s ht v) := by
  obtain ⟨A,hA,h⟩ := power_smooth (n := n) hr hr' ht ht' hp he hγ hγ' hs hs' hsp
  let C := A ^ (2:ℝ)⁻¹
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
  refine ⟨C,hC,fun v u hvR heq hv hu ↦ ?_⟩
  have hs₀ : 0 < s := two_pos.trans_le hs
  have hγ₀ : 0 < γ := (inv_nonneg.mpr ENNReal.toReal_nonneg).trans_lt hγ
  obtain ⟨w,hR,_,hw,hz⟩ := besov_common_approx hs₀ hs' hγ₀ hγ' ht ht' hvR heq hv hu
  have hu' := ae_eq_of_distrib_eq heq
  have hm := power_mem_lp hr hr' ht ht' hp he hu'
  choose hm' _ hb using fun i ↦ h (w i) (hR i)
  have hl := tendsto_power_of_besov hr hr' ht ht' hp he hs₀ hγ₀ hu' hw hz hm hm'
  have hB := tendsto_besov_product hp hC ht ht' hv hu hw hz
  have hn : eHsNorm s (hm.toLp _) ≤ C * (lpBesov γ ht' u ^ (p-1) * lpBesov s ht v) := by
    refine eHsNorm_fatou s hl hB (fun i ↦ ?_)
    rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, eHsNorm_sq, mul_pow]
    have hsq : C ^ 2 = A := by rw [← ENNReal.rpow_two]; exact ENNReal.rpow_inv_rpow two_ne_zero _
    rw [hsq]
    exact hb i
  exact ⟨hm,(eHsNorm_lt_top_iff _ _).mp (hn.trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp.le) hu.ne) hv))),hn⟩

end Strauss.Ten
