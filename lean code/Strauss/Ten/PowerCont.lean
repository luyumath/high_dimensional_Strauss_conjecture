module

public import Strauss.Ten.PowerLp
public import Strauss.Ten.BesovApprox

/-! Convergence of the nonlinear term in L² along the simultaneous approximation. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p : ℝ} {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]

theorem tendsto_power_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    {v : Lp ℂ r₀ μ} {u : Lp ℂ r₁ μ} {w : ℕ → Lp ℂ r₀ μ} {z : ℕ → Lp ℂ r₁ μ}
    (hu : v =ᵐ[μ] u) (hz : ∀ i, w i =ᵐ[μ] z i)
    (hw : Tendsto w atTop (𝓝 v)) (hz' : Tendsto z atTop (𝓝 u))
    {a : Lp ℂ 2 μ} {b : ℕ → Lp ℂ 2 μ}
    (ha : a =ᵐ[μ] powerValue p ∘ ⇑v) (hb : ∀ i, b i =ᵐ[μ] powerValue p ∘ ⇑(w i)) :
    Tendsto b atTop (𝓝 a) := by
  have hx := hz'.eNorm.add (tendsto_const_nhds (x := ‖u‖ₑ))
  have hy := ((ENNReal.continuous_rpow_const (y := p-1)).tendsto _).comp hx
  have hm := ENNReal.Tendsto.mul hy (Or.inr ENNReal.zero_ne_top)
    (tendsto_iff_eNorm_sub_tendsto_zero.mp hw) (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr hp.le) (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,eNorm_ne_top⟩)))
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal p) hm (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at h
  exact tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
      (fun i ↦ power_lp_sub_le hr hr' ht ht' hp he (hz i) hu (hb i) ha))

theorem tendsto_power_of_besov {s γ : ℝ}
    (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hs : 0 < s) (hγ : 0 < γ) {v : SpatialLp n r₀} {u : SpatialLp n r₁}
    (hu : v =ᵐ[volume] u) {w : ℕ → 𝓢(Space n, ℂ)}
    (hw : Tendsto (fun i ↦ lpBesov s ht (v - (w i).toLp r₀ volume)) atTop (𝓝 0))
    (hz : Tendsto (fun i ↦ lpBesov γ ht' (u - (w i).toLp r₁ volume)) atTop (𝓝 0))
    (ha : MemLp (powerValue p ∘ ⇑v) 2 volume)
    (hb : ∀ i, MemLp (powerValue p ∘ ⇑(w i)) 2 volume) :
    Tendsto (fun i ↦ (hb i).toLp _) atTop (𝓝 (ha.toLp _)) := by
  refine tendsto_power_L2 hr hr' ht ht' hp he hu ?_ (tendsto_Lp_of_besov hs ht hw)
    (tendsto_Lp_of_besov hγ ht' hz) ha.coeFn_toLp ?_
  · exact fun i ↦ ((w i).coeFn_toLp r₀ volume).trans ((w i).coeFn_toLp r₁ volume).symm
  · exact fun i ↦ (hb i).coeFn_toLp.trans (((w i).coeFn_toLp r₀ volume).symm.fun_comp _)

end Strauss.Ten
