module

public import Strauss.High.StartTrace
public import Strauss.High.DerivativeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on a finite time interval with one constant for the function and all coordinate derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

theorem cone_coordinate_bound (hu : ContDiffOn ℝ 1 u (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → u (t,x) = 0) (T : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ t ∈ Icc 0 T, ∀ x, |u (t,x)| ≤ A) ∧
      (∀ i, ∀ t ∈ Icc 0 T, ∀ x, |forwardD (coordinateVector i) u (t,x)| ≤ A) := by
  obtain ⟨D,hD,hd⟩ := cone_strip_bound hu.continuousOn hs T
  choose K _ hk using fun i : Fin (n+1) => cone_derivative_bound hu hs T (coordinateVector i)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range K
  exact ⟨max D M, hD.trans (le_max_left _ _), fun t ht x => (hd t ht x).trans
    (le_max_left _ _), fun i t ht x => (hk i t ht x).trans
      ((hM (mem_range_self i)).trans (le_max_right _ _))⟩

theorem linear_comparison (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hu : ContDiffOn ℝ 1 u (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+R < ‖x‖ → u (t,x) = 0) (p : ℝ) :
    ∃ A : ℝ → ℝ, (∀ T, 0 ≤ A T) ∧ ∀ ε ≥ 0,
      let w := ε • V + ε^p • u
      (∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖w (t,x) - ε*V (t,x)‖ ≤ A T*ε^p) ∧
      (∀ T, ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w (t,x) -
          ε*forwardD (coordinateVector i) V (t,x)‖ ≤ A T*ε^p) := by
  choose A hA hbound hder using cone_coordinate_bound hu hs
  refine ⟨A,hA,?_⟩
  intro ε he w
  have hpow := Real.rpow_nonneg he p
  constructor
  · intro T t ht x
    change ‖ε*V (t,x) + ε^p*u (t,x) - ε*V (t,x)‖ ≤ A T*ε^p
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow, mul_comm (A T)]
    exact mul_le_mul_of_nonneg_left (hbound T t ht x) hpow
  · intro T i t ht x
    have hv : ContDiffOn ℝ 1 (ε • V) (forwardDomain n) := hV.const_smul ε
    have hu' : ContDiffOn ℝ 1 (ε^p • u) (forwardDomain n) := hu.const_smul (ε^p)
    have hz : (t,x) ∈ forwardDomain n := ht.1
    unfold w
    rw [forwardD_add hv hu' _ hz, Pi.add_apply, forwardD_smul _ _ _ hz, forwardD_smul (ε^p) _ _ hz,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hpow, mul_comm (A T)]
    exact mul_le_mul_of_nonneg_left (hder T i t ht x) hpow

theorem startWave_comparison (hp : 1 < p) (hb : 0 < b) (hbR : b < R)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0) (hf : ∀ x, V (0,x) = f x) (a B : ℝ) :
    let k := jetAdjust (fun y => |f y|^p)
    let Φ := barrierPhi (n := n) a R b
    ∃ A : ℝ → ℝ, (∀ T, 0 ≤ A T) ∧ ∀ ε ≥ 0,
      let w := startWave V k Φ p B ε
      (∀ T, ∀ t ∈ Icc 0 T, ∀ x, ‖w (t,x) - ε*V (t,x)‖ ≤ A T*ε^p) ∧
      (∀ T, ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w (t,x) -
          ε*forwardD (coordinateVector i) V (t,x)‖ ≤ A T*ε^p) := by
  intro k Φ
  have hf' := exterior_data hs hf
  have hk : ContDiffOn ℝ 1 k (forwardDomain n) :=
    (initial_adjustment hp f hf').1.of_le (by norm_num)
  have hΦ : ContDiffOn ℝ 1 Φ (forwardDomain n) := (barrierPhi_smooth a hb hbR).of_le (by simp)
  have hu : ContDiffOn ℝ 1 (k + B • Φ) (forwardDomain n) := hk.add (hΦ.const_smul B)
  refine linear_comparison (R := R) hV hu ?_ p
  intro t ht x hx
  have hx' : t+b < ‖x‖ := (add_lt_add_right hbR t).trans hx
  have h₁ : k (t,x) = 0 := jetAdjust_outside (datum_power_outside hp hf') ht (.inr hx')
  have h₂ : Φ (t,x) = 0 := by
    unfold Φ barrierPhi
    rw [coneCut_zero (z := (t,x)) b hx.le, zero_mul]
  simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_zero, add_zero]

end Strauss.High.Grid
end
