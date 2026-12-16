module

public import Strauss.High.ForwardWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior vanishing and equality of the mass on the forward half-line. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {w u : ℝ × Space n → ℝ} {z : ℝ × Space n} {p t r : ℝ}

theorem forwardD_germ_zero (v : ℝ × Space n)
    (h : w =ᶠ[𝓝[forwardDomain n] z] 0) :
    forwardD v w =ᶠ[𝓝[forwardDomain n] z] 0 := by
  filter_upwards [h.fderivWithin (𝕜 := ℝ)] with y hy
  rw [forwardD, hy, fderivWithin_zero]
  rfl

theorem forwardWave_germ_zero (hz : z ∈ forwardDomain n)
    (h : w =ᶠ[𝓝[forwardDomain n] z] 0) : forwardWave w z = 0 := by
  have h₂ (v : ℝ × Space n) : forwardD v (forwardD v w) z = 0 :=
    (forwardD_germ_zero v (forwardD_germ_zero v h)).self_of_nhdsWithin hz
  simp only [forwardWave,h₂,Finset.sum_const_zero,sub_zero]

theorem excess_outside (hp : 1 < p)
    (hs : ∀ s ≥ 0, ∀ x, s+r < ‖x‖ → w (s,x) = 0)
    (ht : 0 ≤ t) (x : Space n) (hx : t+r < ‖x‖) : excess p w (t,x) = 0 := by
  have ho : IsOpen {y : ℝ × Space n | y.1+r < ‖y.2‖} :=
    isOpen_lt (continuous_fst.add continuous_const) continuous_snd.norm
  have hz : w =ᶠ[𝓝[forwardDomain n] (t,x)] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show (t,x) ∈ _ from hx)),
      self_mem_nhdsWithin] with y hy hy'
    exact hs y.1 hy' y.2 hy
  rw [excess, forwardWave_germ_zero ht hz, hs t ht x hx, abs_zero,
    Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero]

theorem weighted_total_congr (h : EqOn w u (forwardDomain n)) :
    EqOn (weighted (total w)) (weighted (total u)) time := by
  intro t ht
  have he : (fun x => w (t,x)) = fun x => u (t,x) := funext fun x => h (show (t,x) ∈ _ from ht)
  rw [weighted, weighted, total, total, he]

theorem maxMass_total_congr (h : EqOn w u (forwardDomain n)) :
    maxMass (total w) = maxMass (total u) :=
  congrArg sSup (weighted_total_congr h).image_eq

theorem mass_tail_congr (h : EqOn w u (forwardDomain n))
    (he : Tendsto (weighted (total w)) atTop (𝓝 0)) :
    Tendsto (weighted (total u)) atTop (𝓝 0) :=
  he.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => weighted_total_congr h ht)

end Strauss.High.Grid
end
