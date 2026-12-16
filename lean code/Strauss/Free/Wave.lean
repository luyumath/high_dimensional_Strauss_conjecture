module

public import Strauss.Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped RealInnerProductSpace SchwartzMap

namespace Strauss.Free

variable {n : ℕ}

/-- Manuscript frequency corresponding to a Mathlib Fourier variable. -/
def xi (η : Space n) : Space n := (2 * Real.pi) • η

theorem norm_xi (η : Space n) : ‖xi η‖ = 2 * Real.pi * ‖η‖ := by
  rw [xi, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- The integral in (2.4), with no change of the physical space measure. -/
theorem fourier_normalization (f : Space n → ℂ) (η : Space n) :
    𝓕 f η = ∫ x, Complex.exp ((-⟪x, xi η⟫ : ℝ) * Complex.I) * f x := by
  rw [Real.fourier_eq']
  simp only [xi, real_inner_smul_right, neg_mul, smul_eq_mul]

def cosine (t : ℝ) (η : Space n) : ℝ := Real.cos (t * ‖xi η‖)

/-- The continuous extension at zero in (2.4) and (5.11). -/
def sine (t : ℝ) (η : Space n) : ℝ := t * Real.sinc (t * ‖xi η‖)

@[simp] theorem sine_zero_frequency (t : ℝ) : sine t (0 : Space n) = t := by
  simp [sine, xi]

theorem sine_eq_div (t : ℝ) {η : Space n} (h : η ≠ 0) :
    sine t η = Real.sin (t * ‖xi η‖) / ‖xi η‖ := by
  have hp : ‖xi η‖ ≠ 0 := by rw [norm_xi]; positivity
  by_cases ht : t = 0
  · simp [sine, ht]
  rw [sine, Real.sinc_of_ne_zero (mul_ne_zero ht hp)]
  field_simp

theorem abs_sine_le (t : ℝ) (η : Space n) : |sine t η| ≤ |t| := by
  rw [sine, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

theorem symbol_memLp (m : Space n → ℝ) (hm : Continuous m)
    (B : ℝ) (hb : ∀ η, |m η| ≤ B) (u : L2 n) :
    MemLp (fun η ↦ m η • u η) 2 volume := by
  refine ((Lp.memLp u).norm.const_mul B).mono'
    (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)) (.of_forall fun η ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb η) (norm_nonneg _)

def applySymbol (m : Space n → ℝ) (hm : Continuous m)
    (B : ℝ) (hb : ∀ η, |m η| ≤ B) (u : L2 n) : L2 n :=
  (symbol_memLp m hm B hb u).toLp _

theorem norm_applySymbol_sub_le (m : Space n → ℝ) (hm : Continuous m)
    (B : ℝ) (hb : ∀ η, |m η| ≤ B) (u v : L2 n) :
    ‖applySymbol m hm B hb u - applySymbol m hm B hb v‖ ≤ B * ‖u - v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (applySymbol m hm B hb u) (applySymbol m hm B hb v),
    Lp.coeFn_sub u v, (symbol_memLp m hm B hb u).coeFn_toLp,
    (symbol_memLp m hm B hb v).coeFn_toLp] with η h₁ h₂ hu hv
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply]
  unfold applySymbol
  rw [hu, hv, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb η) (norm_nonneg _)

theorem continuous_cosine (t : ℝ) : Continuous (cosine (n := n) t) := by
  unfold cosine xi
  fun_prop

theorem continuous_sine (t : ℝ) : Continuous (sine (n := n) t) := by
  unfold sine xi
  exact continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))

/-- Free evolution on the complexified data space. -/
def wave (t : ℝ) (h k : L2 n) : L2 n :=
  𝓕⁻ (applySymbol (cosine t) (continuous_cosine t) 1
    (fun _ ↦ Real.abs_cos_le_one _) (𝓕 h) +
    applySymbol (sine t) (continuous_sine t) |t| (abs_sine_le t) (𝓕 k))

/-- (2.4) for the Plancherel extension, for each fixed time. -/
theorem fourier_wave (t : ℝ) (h k : L2 n) :
    (fun η : Space n ↦ (𝓕 (wave t h k) : L2 n) η) =ᵐ[volume] fun η ↦
      cosine t η • (𝓕 h : L2 n) η + sine t η • (𝓕 k : L2 n) η := by
  rw [wave, fourier_fourierInv_eq]
  exact (Lp.coeFn_add _ _).trans
    (((symbol_memLp (cosine t) (continuous_cosine t) 1
      (fun _ ↦ Real.abs_cos_le_one _) (𝓕 h)).coeFn_toLp).add
    ((symbol_memLp (sine t) (continuous_sine t) |t| (abs_sine_le t) (𝓕 k)).coeFn_toLp))

theorem fourier_wave_schwartz (t : ℝ) (h k : 𝓢(Space n, ℂ)) :
    (fun η : Space n ↦ (𝓕 (wave t (h.toLp 2) (k.toLp 2)) : L2 n) η) =ᵐ[volume] fun η ↦
      cosine t η • (𝓕 h) η + sine t η • (𝓕 k) η := by
  have hw := fourier_wave t (h.toLp 2) (k.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq] at hw
  filter_upwards [hw, (𝓕 h).coeFn_toLp 2, (𝓕 k).coeFn_toLp 2] with η he hh hk
  rw [he, hh, hk]

/-- Lemma 2.A1 (3). Uniform on the closed time interval, including time zero. -/
theorem norm_wave_sub_le {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (h k h' k' : L2 n) :
    ‖wave t h k - wave t h' k'‖ ≤ ‖h - h'‖ + T * ‖k - k'‖ := by
  rw [← Lp.norm_fourier_eq, fourier_sub, wave, wave, fourier_fourierInv_eq,
    fourier_fourierInv_eq, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_applySymbol_sub_le _ _ _ _ _ _).trans ?_
    rw [one_mul, ← fourier_sub, Lp.norm_fourier_eq]
  · refine (norm_applySymbol_sub_le _ _ _ _ _ _).trans ?_
    rw [abs_of_nonneg ht, ← fourier_sub, Lp.norm_fourier_eq]
    exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)

open Filter Topology

/-- Lemma 2.A1 (3), convergence at every fixed nonnegative time. -/
theorem tendsto_wave {h k : L2 n} {h' k' : ℕ → L2 n}
    (hh : Tendsto h' atTop (𝓝 h)) (hk : Tendsto k' atTop (𝓝 k))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j ↦ wave t (h' j) (k' j)) atTop (𝓝 (wave t h k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hh hk ⊢
  refine squeeze_zero (fun j ↦ norm_nonneg _)
    (fun j ↦ norm_wave_sub_le ht le_rfl (h' j) (k' j) h k) ?_
  simpa only [mul_zero, add_zero] using hh.add (hk.const_mul t)

/-- The fixed exterior in the limiting argument of Lemma 2.A1 (3). -/
theorem zero_outside_of_tendsto {u : ℕ → L2 n} {v : L2 n} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 v))
    (hs : ∀ᶠ j in atTop, ∀ᵐ x ∂volume, r < ‖x‖ → u j x = 0) :
    ∀ᵐ x ∂volume, r < ‖x‖ → v x = 0 := by
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  have hzero : ∀ᵐ x ∂volume, ∀ j, N ≤ j → r < ‖x‖ → u j x = 0 := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : N ≤ j
    · exact (hN j hj).mono fun _ hx _ ↦ hx
    · exact .of_forall fun _ h ↦ (hj h).elim
  filter_upwards [hlim, hzero] with x hx hz
  intro hr
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  exact (hz (φ j) hj hr).symm

/-- The countable union of fixed exteriors in Lemma 2.A1 (3).
The sequence is indexed starting at zero, so the radii use j + 1. -/
theorem zero_outside_limit {u : ℕ → L2 n} {v : L2 n} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 v))
    (hs : ∀ j : ℕ, ∀ᵐ x ∂volume, r + 1 / ((j : ℝ) + 1) < ‖x‖ → u j x = 0) :
    ∀ᵐ x ∂volume, r < ‖x‖ → v x = 0 := by
  have hfix (l : ℕ) : ∀ᵐ x ∂volume, r + 1 / ((l : ℝ) + 1) < ‖x‖ → v x = 0 := by
    apply zero_outside_of_tendsto hu
    filter_upwards [eventually_ge_atTop l] with j hj
    filter_upwards [hs j] with x hx
    intro h
    apply hx
    exact lt_of_le_of_lt (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hj) 1)) r) h
  filter_upwards [ae_all_iff.2 hfix] with x hx
  intro h
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  exact hx l (by rwa [add_comm, ← lt_sub_iff_add_lt])

end Strauss.Free
