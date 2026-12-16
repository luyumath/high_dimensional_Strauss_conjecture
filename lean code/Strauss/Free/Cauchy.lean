module

public import Strauss.Free.Joint

/-! The real wave equation and both traces in Lemma 2.A1 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Free
variable {n : ℕ}

theorem complexify_laplacian (h : 𝓢(Space n, ℝ)) :
    complexify (Δ h) = Δ (complexify h) := by
  ext x
  rw [complexify, SchwartzMap.postcompCLM_apply, SchwartzMap.laplacian_apply,
    SchwartzMap.laplacian_apply]
  exact ((h.smooth 2).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)).symm

theorem contDiff_realWave (h k : 𝓢(Space n, ℝ)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space n ↦ realWave p.1 h k p.2) :=
  Complex.reCLM.contDiff.comp (contDiff_smoothWave (complexify h) (complexify k))

theorem hasDerivAt_realWave (h k : 𝓢(Space n, ℝ)) (x : Space n) (t : ℝ) :
    HasDerivAt (fun u ↦ realWave u h k x) (realWave t k (Δ h) x) t := by
  unfold realWave
  rw [complexify_laplacian]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_smoothWave (complexify h) (complexify k) x t)

theorem laplacian_realWave (h k : 𝓢(Space n, ℝ)) (t : ℝ) :
    Δ (realWave t h k) = realWave t (Δ h) (Δ k) := by
  have he : complexify (Δ (realWave t h k)) = complexify (realWave t (Δ h) (Δ k)) := by
    rw [complexify_laplacian, complexify_realWave, complexify_realWave, laplacian_smoothWave,
      complexify_laplacian, complexify_laplacian]
  ext x
  exact congrArg (fun f : 𝓢(Space n, ℂ) ↦ (f x).re) he

theorem hasDerivAt_velocity (h k : 𝓢(Space n, ℝ)) (x : Space n) (t : ℝ) :
    HasDerivAt (fun u ↦ realWave u k (Δ h) x) (Δ (realWave t h k) x) t := by
  rw [laplacian_realWave]
  exact hasDerivAt_realWave k (Δ h) x t

theorem wave_equation (h k : 𝓢(Space n, ℝ)) (t : ℝ) (x : Space n) :
    deriv (deriv (fun u ↦ realWave u h k x)) t - Δ (⇑(realWave t h k)) x = 0 := by
  have he : deriv (fun u ↦ realWave u h k x) = fun v ↦ realWave v k (Δ h) x :=
    funext fun v ↦ (hasDerivAt_realWave h k x v).deriv
  rw [he, (hasDerivAt_velocity h k x t).deriv, SchwartzMap.laplacian_apply, sub_self]

theorem initial_data (h k : 𝓢(Space n, ℝ)) (x : Space n) :
    realWave 0 h k x = h x ∧
      derivWithin (fun u ↦ realWave u h k x) Strauss.time 0 = k x := by
  have hd := (hasDerivAt_realWave h k x 0).hasDerivWithinAt (s := Strauss.time)
  rw [realWave_zero, hd.derivWithin (uniqueDiffWithinAt_Ici 0), realWave_zero]
  exact ⟨rfl, rfl⟩

/-- The real Schwartz evolution for arbitrary smooth compactly supported data. -/
theorem smooth_compact_cauchy (h k : Space n → ℝ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hk : ContDiff ℝ ∞ k) (kc : HasCompactSupport k) :
    let v := fun t ↦ realWave t (hc.toSchwartzMap hh) (kc.toSchwartzMap hk)
    ContDiff ℝ ∞ (fun p : ℝ × Space n ↦ v p.1 p.2) ∧
    (∀ t η, 𝓕 (fun x ↦ (v t x : ℂ)) η =
      cosine t η • 𝓕 (fun x ↦ (h x : ℂ)) η +
      sine t η • 𝓕 (fun x ↦ (k x : ℂ)) η) ∧
    (∀ x, v 0 x = h x ∧ derivWithin (fun u ↦ v u x) Strauss.time 0 = k x) ∧
    ∀ t x, deriv (deriv (fun u ↦ v u x)) t - Δ (⇑(v t)) x = 0 := by
  let f := hc.toSchwartzMap hh
  let g := kc.toSchwartzMap hk
  exact ⟨contDiff_realWave f g, fun t η ↦ fourier_realWave t f g η,
    initial_data f g, wave_equation f g⟩

end Strauss.Free
