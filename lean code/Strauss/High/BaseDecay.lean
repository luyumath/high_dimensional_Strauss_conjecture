module

public import Strauss.High.InitialTime
public import Strauss.High.FreeDecayBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first estimate for the corrected free wave, with a constant independent of the amplitude. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

def baseWave (V : ℝ × Space n → ℝ) (f : SpatialTest n) (p ε : ℝ) (z : ℝ × Space n) : ℝ :=
  V z + ε^(p-1) * jetAdjust (fun y => |f y|^p) z

theorem datum_power_outside (hp : 1 < p) (hf : ∀ y, b < ‖y‖ → f y = 0)
    (y : Space n) (hy : b < ‖y‖) : |f y|^p = 0 := by
  rw [hf _ hy, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]

theorem baseWave_outside (hp : 1 < p) (hf : ∀ y, b < ‖y‖ → f y = 0)
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (ht : 0 ≤ t) (hx : t+b < ‖x‖) (ε : ℝ) :
    baseWave V f p ε (t,x) = 0 ∧ forwardWave (jetAdjust (fun y => |f y|^p)) (t,x) = 0 := by
  have h : ∀ y, b < ‖y‖ → (fun x => |f x|^p) y = 0 := datum_power_outside hp hf
  refine ⟨?_,jetAdjust_wave_outside h ht (.inr hx)⟩
  rw [baseWave, hs t ht x hx, jetAdjust_outside h ht (.inr hx), mul_zero, add_zero]

theorem adjustment_decay (hp : 1 < p) (hf : ∀ y, b < ‖y‖ → f y = 0) (a : ℝ) :
    let k := jetAdjust (fun y => |f y|^p)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ≥ 0, ∀ x : Space n,
      |k (t,x)| ≤ A*(1+t)^(-a) ∧ |forwardWave k (t,x)| ≤ B*(1+t)^(-a-2) := by
  have h : ∀ y, b < ‖y‖ → (fun x => |f x|^p) y = 0 := datum_power_outside hp hf
  obtain ⟨L,hL⟩ := datum_power_lipschitz hp f
  have hc := jetAdjust_c2 hL
  obtain ⟨A,hA,h₁⟩ := cone_compact_decay hc.continuousOn (b := b) (T := 2)
    (fun _ ht _ hx => jetAdjust_outside h ht (.inr hx))
    (fun _ ht _ => jetAdjust_outside h (by linarith) (.inl ht.le)) a
  obtain ⟨B,hB,h₂⟩ := cone_compact_decay (forwardWave_continuous hc) (b := b) (T := 2)
    (fun _ ht _ hx => jetAdjust_wave_outside h ht (.inr hx))
    (fun _ ht _ => jetAdjust_wave_outside h (by linarith) (.inl ht)) (a+2)
  exact ⟨A,B,hA,hB,fun t ht x => ⟨h₁ t ht x, by
    rw [show -a - 2 = -(a+2) by ring]
    exact h₂ t ht x⟩⟩

theorem baseWave_decay (hn : 11 ≤ n) (hp : 1 < p) (ha : a < m n)
    (hf : ∀ y, b < ‖y‖ → f y = 0)
    (hdec : ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < m n → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x : Space n,
      |V (t,x)| ≤ C*(1+t+‖x‖)^(-m n)*(1+|t-‖x‖|)^(-ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |baseWave V f p ε (t,x)| ≤ C*(1+t)^(-a) := by
  obtain ⟨D,hD,h⟩ := free_decay_alpha hn ha hdec
  obtain ⟨A,_,hA,_,h₁⟩ := adjustment_decay hp hf a
  refine ⟨D+A,add_nonneg hD hA,?_⟩
  intro ε hε t ht x
  rw [baseWave,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h t ht x) ?_)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hε.1.le hε.2
    (by linarith : 0 ≤ p-1))).trans (h₁ t ht x).1

end Strauss.High.Grid
end
