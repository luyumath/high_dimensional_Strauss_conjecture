module

public import Strauss.Ten.BesovCut
public import Strauss.Ten.LpEmbed

/-! Real compact smooth approximation in two Besov norms with one sequence. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {σ τ : ℝ}

theorem tendsto_total_error (hs : 0 < σ) (hs' : σ < 4) (ht : r ≠ ⊤)
    {v : SpatialLp n r} (hv : lpBesov σ ht v < ⊤) {w : ℕ → SpatialLp n r}
    (hw : ∀ N, lpBesov σ ht (lowSum ht N v - w N) < (2:ℝ≥0∞)⁻¹ ^ N) :
    Tendsto (fun N ↦ lpBesov σ ht (v - w N)) atTop (𝓝 0) := by
  have h := (tendsto_lowSum_error hs hs' ht v hv).add
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun N ↦ (lpBesov_sub_triangle σ ht v (lowSum ht N v) (w N)).trans
      (add_le_add le_rfl (hw N).le))

theorem besov_common_approx (hs : 0 < σ) (hs' : σ < 4) (hτ : 0 < τ) (hτ' : τ < 4)
    (ht : r ≠ ⊤) (ht' : q ≠ ⊤) {v : SpatialLp n r} {u : SpatialLp n q} (hr : AEReal (⇑v))
    (h : (v : 𝓢'(Space n, ℂ)) = (u : 𝓢'(Space n, ℂ)))
    (hv : lpBesov σ ht v < ⊤) (hu : lpBesov τ ht' u < ⊤) :
    ∃ w : ℕ → 𝓢(Space n, ℂ), (∀ N, RealValued (⇑(w N))) ∧ (∀ N, HasCompactSupport (⇑(w N))) ∧
      Tendsto (fun N ↦ lpBesov σ ht (v - (w N).toLp r volume)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ lpBesov τ ht' (u - (w N).toLp q volume)) atTop (𝓝 0) := by
  have hc : ∀ N : ℕ, ∃ f : 𝓢(Space n, ℂ), RealValued (⇑f) ∧ HasCompactSupport (⇑f) ∧
      lpBesov σ ht (lowSum ht N v - f.toLp r volume) < (2:ℝ≥0∞)⁻¹ ^ N ∧
      lpBesov τ ht' (lowSum ht' N u - f.toLp q volume) < (2:ℝ≥0∞)⁻¹ ^ N := by
    intro N
    obtain ⟨f,hf,R,hfr,_,_,ha,hb⟩ := exists_common_cut hs' hτ' ht ht' hr h N
    exact ⟨compactApprox R hf,compactApprox_real R hf hfr,compactApprox_support R hf,ha,hb⟩
  choose w hw hcw h1 h2 using hc
  exact ⟨w,hw,hcw,tendsto_total_error hs hs' ht hv h1,tendsto_total_error hτ hτ' ht' hu h2⟩


theorem tendsto_lpBesov_norm (ht : r ≠ ⊤) {v : SpatialLp n r} {w : ℕ → SpatialLp n r}
    (hw : Tendsto (fun i ↦ lpBesov σ ht (v - w i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ lpBesov σ ht (w i)) atTop (𝓝 (lpBesov σ ht v)) := by
  have h := tendsto_const_nhds (x := lpBesov σ ht v) (f := (atTop : Filter ℕ))
  have ha := ENNReal.Tendsto.sub h hw (Or.inr ENNReal.zero_ne_top)
  have hb := h.add hw
  rw [tsub_zero] at ha
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb (fun i ↦ tsub_le_iff_right.mpr ?_)
    (fun i ↦ ?_)
  · simpa only [add_sub_cancel] using lpBesov_add_le σ ht (w i) (v - w i)
  · simpa only [add_sub_cancel, lpBesov_sub_rev σ ht (w i) v] using
      lpBesov_add_le σ ht v (w i - v)

theorem tendsto_smoothBesov (ht : r ≠ ⊤) {v : SpatialLp n r} {w : ℕ → 𝓢(Space n, ℂ)}
    (hw : Tendsto (fun i ↦ lpBesov σ ht (v - (w i).toLp r volume)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ smoothBesov σ r (w i)) atTop (𝓝 (lpBesov σ ht v)) := by
  simpa only [lpBesov_smooth] using tendsto_lpBesov_norm ht hw

theorem tendsto_Lp_of_besov (hs : 0 < σ) (ht : r ≠ ⊤) {v : SpatialLp n r}
    {w : ℕ → SpatialLp n r} (hw : Tendsto (fun i ↦ lpBesov σ ht (v - w i)) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 v) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (embedConst σ)) hw
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ bot_le) ?_)
  filter_upwards [hw.eventually_lt_const ENNReal.zero_lt_top] with i hi
  rw [eNorm_sub_rev]
  exact lpBesov_self hs ht _ hi

end Strauss.Ten
