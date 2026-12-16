module

public import Strauss.Ten.SpatialCast
public import Strauss.Ten.TenLinear
public import Strauss.Ten.LpEmbed

/-! Identify the frequency norm on an L² field with the Besov norm of its Lʳ representative. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {f : L2 n}

def fieldBesov (σ : ℝ) (r : ℝ≥0∞) (f : L2 n) : ℝ≥0∞ :=
  eFreqNorm σ (fun j ↦ eLpNorm (blockTwo j f) r volume)

omit [Fact (1 ≤ r)] in
theorem fieldBesov_block_mem (hf : fieldBesov σ r f < ⊤) (j : ℕ) :
    MemLp (blockTwo j f) r volume := by
  have hb : ENNReal.ofReal (dyadic σ j) * eLpNorm (blockTwo j f) r volume ≤ fieldBesov σ r f :=
    ENNReal.le_lqNorm two_ne_zero
      (fun i ↦ ENNReal.ofReal (dyadic σ i) * eLpNorm (blockTwo i f) r volume) j
  exact ENNReal.lt_top_of_mul_ne_top_right (hb.trans_lt hf).ne
    (ENNReal.ofReal_ne_zero_iff.mpr (dyadic_pos _ _))

theorem fieldBesov_mem (hf : fieldBesov σ r f < ⊤) :
    MemBesov σ r (f : 𝓢'(Space n, ℂ)) := by
  let u (j : ℕ) := spatialValue r (blockTwo j f)
  have he (j : ℕ) : distribBlock j (f : 𝓢'(Space n, ℂ)) = (u j : 𝓢'(Space n, ℂ)) :=
    (distribBlock_two j f).trans
      (Rd.toTemperedDistribution_eq_of_ae_eq (spatialValue_ae (fieldBesov_block_mem hf j)).symm)
  rw [memBesov_iff_freq u he]
  simpa only [fieldBesov,u,fun j ↦ spatialValue_eNorm (fieldBesov_block_mem hf j)] using hf

theorem fieldBesov_memLp (hs : 0 < σ) (hf : fieldBesov σ r f < ⊤) : MemLp f r volume := by
  obtain ⟨v,he⟩ := (fieldBesov_mem hf).exists_lp hs
  exact (Lp.memLp v).ae_eq (ae_eq_of_distrib_eq he).symm

theorem fieldBesov_eq (hr : r ≠ ⊤) (σ : ℝ) {v : SpatialLp n r} (he : ⇑v =ᵐ[volume] ⇑f) :
    fieldBesov σ r f = lpBesov σ hr v := by
  unfold fieldBesov lpBesov
  refine congrArg _ (funext fun j ↦ ?_)
  have hd : (blockTwo j f : 𝓢'(Space n, ℂ)) = (blockLp hr j v : 𝓢'(Space n, ℂ)) := by
    rw [← distribBlock_two,← distribBlock_lp,Rd.toTemperedDistribution_eq_of_ae_eq he]
  exact (eLpNorm_congr_ae (ae_eq_of_distrib_eq hd)).trans (Lp.eNorm_def _).symm

theorem fieldBesov_cast (hr : r ≠ ⊤) (hs : 0 < σ) (hf : fieldBesov σ r f < ⊤) :
    ⇑(spatialValue r f) =ᵐ[volume] ⇑f ∧
    lpBesov σ hr (spatialValue r f) = fieldBesov σ r f := by
  have he := spatialValue_ae (fieldBesov_memLp hs hf)
  exact ⟨he,(fieldBesov_eq hr σ he).symm⟩

theorem lpBesov_base (n : ℕ) (hr : r ≠ ⊤) (hs : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SpatialLp n r,
      ‖v‖ₑ ≤ ENNReal.ofReal C * lpBesov σ hr v := by
  obtain ⟨C,hC,h⟩ := lpBesov_gain (n := n) (q := r) le_rfl hr (by simpa using hs)
  refine ⟨C,hC,fun v ↦ ?_⟩
  rcases lt_or_eq_of_le (le_top : lpBesov σ hr v ≤ ⊤) with hv|hv
  · rw [Lp.eNorm_def]
    exact h v hv
  · rw [hv, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top

end Strauss.Ten
