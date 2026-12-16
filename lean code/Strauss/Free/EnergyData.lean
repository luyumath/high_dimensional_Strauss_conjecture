module

public import Strauss.Free.Mollify

/-! The real L² evolution and the limiting support argument of Lemma 2.A1 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Metric

namespace Strauss.Free
variable {n : ℕ}

def embed : RealL2 n →L[ℝ] L2 n := Complex.ofRealCLM.compLpL 2 volume

def projectReal : L2 n →L[ℝ] RealL2 n := Complex.reCLM.compLpL 2 volume

/-- Real-valued L² evolution. Its complexification is the original Fourier formula. -/
def realEvolution (t : ℝ) (h k : RealL2 n) : RealL2 n :=
  projectReal (wave t (embed h) (embed k))

theorem project_embed (h : RealL2 n) : projectReal (embed h) = h := by
  apply Lp.ext
  unfold projectReal embed
  filter_upwards [Complex.reCLM.coeFn_compLpL (Complex.ofRealCLM.compLpL 2 volume h),
    Complex.ofRealCLM.coeFn_compLpL h] with x hx hy
  rw [hx, hy]
  rfl

theorem embed_toLp (h : 𝓢(Space n, ℝ)) :
    embed (h.toLp 2) = (complexify h).toLp 2 := by
  apply Lp.ext
  unfold embed
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (h.toLp 2),
    h.coeFn_toLp 2, (complexify h).coeFn_toLp 2] with x hx hy hz
  rw [hx, hy, hz]
  rfl

theorem embed_realWave_toLp (h k : 𝓢(Space n, ℝ)) (t : ℝ) :
    embed ((realWave t h k).toLp 2) = wave t (embed (h.toLp 2)) (embed (k.toLp 2)) := by
  rw [embed_toLp, embed_toLp, embed_toLp, realWave_toLp]

theorem realEvolution_schwartz (t : ℝ) (h k : 𝓢(Space n, ℝ)) :
    realEvolution t (h.toLp 2) (k.toLp 2) = (realWave t h k).toLp 2 := by
  rw [realEvolution, ← embed_realWave_toLp, project_embed]

private theorem exists_approx (u : RealL2 n) :
    ∃ g : ℕ → 𝓢(Space n, ℝ), Tendsto (fun j ↦ (g j).toLp 2) atTop (𝓝 u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℝ) (μ := (volume : Measure (Space n)))
    (p := 2) (by simp)
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose g hg using hv
  refine ⟨g, hlim.congr' (Eventually.of_forall fun j ↦ ?_)⟩
  exact (hg j).symm

private theorem real_closed {u : ℕ → L2 n} {v : L2 n} (hu : Tendsto u atTop (𝓝 v))
    (he : ∀ j, embed (projectReal (u j)) = u j) : embed (projectReal v) = v := by
  have hc : IsClosed {w : L2 n | embed (projectReal w) = w} :=
    isClosed_eq (embed.continuous.comp projectReal.continuous) continuous_id
  exact hc.mem_of_tendsto hu (Eventually.of_forall he)

theorem embed_realEvolution {t : ℝ} (ht : 0 ≤ t) (h k : RealL2 n) :
    embed (realEvolution t h k) = wave t (embed h) (embed k) := by
  obtain ⟨u, hu⟩ := exists_approx h
  obtain ⟨v, hv⟩ := exists_approx k
  have hw := tendsto_wave (embed.continuous.continuousAt.tendsto.comp hu)
    (embed.continuous.continuousAt.tendsto.comp hv) ht
  unfold realEvolution
  apply real_closed hw
  intro j
  simp only [Function.comp_apply, ← embed_realWave_toLp, project_embed]

theorem fourier_realEvolution {t : ℝ} (ht : 0 ≤ t) (h k : RealL2 n) :
    (fun η ↦ (𝓕 (embed (realEvolution t h k)) : L2 n) η) =ᵐ[volume]
      fun η ↦ cosine t η • (𝓕 (embed h) : L2 n) η + sine t η • (𝓕 (embed k) : L2 n) η := by
  rw [embed_realEvolution ht]
  exact fourier_wave _ _ _

theorem wave_zero_outside [Fact (0 < n)] {h k : RealL2 n} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ᵐ x ∂volume, R < ‖x‖ → h x = 0) (hk : ∀ᵐ x ∂volume, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) : ∀ᵐ x ∂volume, R + t < ‖x‖ → wave t (embed h) (embed k) x = 0 := by
  have hw := tendsto_wave (embed.continuous.continuousAt.tendsto.comp (tendsto_compactData hh))
    (embed.continuous.continuousAt.tendsto.comp (tendsto_compactData hk)) ht
  refine zero_outside_limit hw ?_
  intro j
  simp only [Function.comp_apply, embed_toLp, ← realWave_toLp]
  filter_upwards [(complexify (realWave t (compactData hh j) (compactData hk j))).coeFn_toLp 2]
    with x he
  intro hx
  have hr : 0 < R + 1 / ((j : ℝ) + 1) := by positivity
  have hs := realWave_zero_outside hr (compactData_zero hh j) (compactData_zero hk j)
    ht (x := x) (by linarith)
  rw [he, complexify_apply, hs, Complex.ofReal_zero]

/-- Only L² control is needed in the limiting support argument. -/
theorem realEvolution_zero_outside [Fact (0 < n)] {h k : RealL2 n} {R t : ℝ} (hR : 0 < R)
    (hh : ∀ᵐ x ∂volume, R < ‖x‖ → h x = 0) (hk : ∀ᵐ x ∂volume, R < ‖x‖ → k x = 0)
    (ht : 0 ≤ t) : ∀ᵐ x ∂volume, R + t < ‖x‖ → realEvolution t h k x = 0 := by
  unfold realEvolution projectReal
  filter_upwards [Complex.reCLM.coeFn_compLpL (wave t (embed h) (embed k)),
    wave_zero_outside hR hh hk ht] with x hx hw
  intro hr
  rw [hx, hw hr, map_zero]

end Strauss.Free
