module

public import Strauss.Free.EnergyData
public import Strauss.Free.Uniform

/-! The angular Fourier convention of (2.4), smooth Cauchy data and the real Plancherel limit. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Metric Set

namespace Strauss.Free
variable {n : ℕ}

/-- The manuscript transform of a real integrable function at the angular frequency ζ. -/
def angularFourier (f : Space n → ℝ) (ζ : Space n) : ℂ :=
  ∫ x, Complex.exp ((-⟪x, ζ⟫ : ℝ) * Complex.I) * (f x : ℂ)

theorem angularFourier_xi (f : Space n → ℝ) (η : Space n) :
    angularFourier f (xi η) = 𝓕 (fun x ↦ (f x : ℂ)) η :=
  (fourier_normalization _ η).symm

theorem xi_surjective : Function.Surjective (xi (n := n)) := fun ζ ↦
  ⟨(2 * Real.pi)⁻¹ • ζ, smul_inv_smul₀ (by positivity : 2 * Real.pi ≠ 0) ζ⟩

theorem sine_angular (t : ℝ) (η : Space n) :
    sine t η = if xi η = 0 then t else Real.sin (t * ‖xi η‖) / ‖xi η‖ := by
  by_cases h : η = 0
  · subst η
    simp [xi]
  have he : xi η ≠ 0 := by unfold xi; exact smul_ne_zero (by positivity) h
  rw [ite_eq_right he, sine_eq_div t h]

/-- Formula (2.4) in the angular variable, including zero. -/
theorem freeFourier (t : ℝ) (h k : 𝓢(Space n, ℝ)) (ζ : Space n) :
    angularFourier (realWave t h k) ζ =
      Real.cos (t * ‖ζ‖) • angularFourier h ζ +
        (if ζ = 0 then t else Real.sin (t * ‖ζ‖) / ‖ζ‖) • angularFourier k ζ := by
  obtain ⟨η, rfl⟩ := xi_surjective ζ
  rw [angularFourier_xi, angularFourier_xi, angularFourier_xi, ← sine_angular]
  exact fourier_realWave t h k η

/-- Lemma 2.A1 for real compactly supported smooth inputs. -/
theorem freeCone (hn : 2 ≤ n) (h k : Space n → ℝ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hk : ContDiff ℝ ∞ k) (kc : HasCompactSupport k) {R : ℝ} (hR : 0 < R) :
    let v := fun t ↦ realWave t (hc.toSchwartzMap hh) (kc.toSchwartzMap hk)
    ContDiff ℝ ∞ (fun p : ℝ × Space n ↦ v p.1 p.2) ∧
    (∀ t ζ, angularFourier (v t) ζ =
      Real.cos (t * ‖ζ‖) • angularFourier h ζ +
        (if ζ = 0 then t else Real.sin (t * ‖ζ‖) / ‖ζ‖) • angularFourier k ζ) ∧
    (∀ x, v 0 x = h x ∧ derivWithin (fun u ↦ v u x) Strauss.time 0 = k x) ∧
    (∀ t x, deriv (deriv (fun u ↦ v u x)) t - Δ (⇑(v t)) x = 0) ∧
    ((∀ x, R < ‖x‖ → h x = 0) → (∀ x, R < ‖x‖ → k x = 0) →
      ∀ t : ℝ, 0 ≤ t → ∀ x, R + t < ‖x‖ → v t x = 0) := by
  let _ : Fact (0 < n) := ⟨by omega⟩
  let f := hc.toSchwartzMap hh
  let g := kc.toSchwartzMap hk
  exact ⟨contDiff_realWave f g, fun t ↦ freeFourier t f g, initial_data f g,
    wave_equation f g, fun h₀ k₀ _ ht _ hx ↦
      realWave_zero_outside (h := f) (k := g) hR h₀ k₀ ht hx⟩

theorem norm_embed (h : RealL2 n) : ‖embed h‖ = ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  unfold embed
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL h] with x hx
  rw [hx]
  exact Complex.norm_real _

theorem norm_realEvolution_sub_le {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T)
    (h k h' k' : RealL2 n) :
    ‖realEvolution t h k - realEvolution t h' k'‖ ≤ ‖h - h'‖ + T * ‖k - k'‖ := by
  rw [← norm_embed, map_sub, embed_realEvolution ht, embed_realEvolution ht]
  refine (norm_wave_sub_le ht hT _ _ _ _).trans_eq ?_
  rw [← map_sub, ← map_sub, norm_embed, norm_embed]

theorem tendstoUniformlyOn_realEvolution {h k : ℕ → RealL2 n} {u v : RealL2 n}
    (hh : Tendsto h atTop (𝓝 u)) (hk : Tendsto k atTop (𝓝 v)) (T : ℝ) :
    TendstoUniformlyOn (fun j t ↦ realEvolution t (h j) (k j))
      (fun t ↦ realEvolution t u v) atTop (Icc 0 T) := by
  have hl : Tendsto (fun j ↦ ‖h j - u‖ + T * ‖k j - v‖) atTop (𝓝 0) := by
    simpa using (hh.sub_const u).norm.add ((hk.sub_const v).norm.const_mul T)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with j hj
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_realEvolution_sub_le ht.1 ht.2 _ _ _ _) hj

end Strauss.Free
