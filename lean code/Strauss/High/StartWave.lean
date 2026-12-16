module

public import Strauss.High.ForwardScalar
public import Strauss.High.StartThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial supersolution and the normalization of its excess. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}
variable {Φ Ψ : ℝ × Space n → ℝ} {A B C D : ℝ}

def startWave (V k Φ : ℝ × Space n → ℝ) (p B ε : ℝ) : ℝ × Space n → ℝ :=
  ε • V + ε^p • (k + B • Φ)

theorem startWave_apply (z : ℝ × Space n) :
    startWave V k Φ p B ε z = ε*V z + ε^p*(k z + B*Φ z) := rfl

theorem startWave_factor (hp : 1 < p) (hε : 0 ≤ ε) (z : ℝ × Space n) :
    startWave V (jetAdjust (fun y => |f y|^p)) Φ p B ε z =
      ε*(baseWave V f p ε z + B*ε^(p-1)*Φ z) := by
  rw [startWave_apply, cutoff_pow_split hε hp, baseWave]
  ring

theorem startWave_c2 (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hk : ContDiffOn ℝ 2 k (forwardDomain n)) (hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n)) :
    ContDiffOn ℝ 2 (startWave V k Φ p B ε) (forwardDomain n) :=
  (hV.const_smul ε).add ((hk.add (hΦ.const_smul B)).const_smul (ε^p))

theorem startWave_derivative (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hk : ContDiffOn ℝ 1 k (forwardDomain n)) (hΦ : ContDiffOn ℝ 1 Φ (forwardDomain n))
    (v : ℝ × Space n) (hz : z ∈ forwardDomain n) :
    forwardD v (startWave V k Φ p B ε) z =
      ε*forwardD v V z + ε^p*(forwardD v k z + B*forwardD v Φ z) := by
  have h₁ : ContDiffOn ℝ 1 (ε • V) (forwardDomain n) := hV.const_smul ε
  have h₂ : ContDiffOn ℝ 1 (B • Φ) (forwardDomain n) := hΦ.const_smul B
  have h₃ : ContDiffOn ℝ 1 (ε^p • (k+B • Φ)) (forwardDomain n) :=
    (hk.add h₂).const_smul (ε^p)
  rw [startWave, forwardD_add h₁ h₃ v hz, Pi.add_apply, forwardD_smul _ _ _ hz,
    forwardD_smul (ε^p) _ _ hz, Pi.smul_apply, Pi.smul_apply, forwardD_add hk h₂ v hz,
    Pi.add_apply, forwardD_smul B _ _ hz]
  rfl

theorem startWave_operator (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hk : ContDiffOn ℝ 2 k (forwardDomain n)) (hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n))
    (hz : z ∈ forwardDomain n) (hzero : forwardWave V z = 0) :
    forwardWave (startWave V k Φ p B ε) z =
      ε^p*(forwardWave k z + B*forwardWave Φ z) := by
  have h₂ : ContDiffOn ℝ 2 (B • Φ) (forwardDomain n) := hΦ.const_smul B
  have h₃ : ContDiffOn ℝ 2 (k + B • Φ) (forwardDomain n) := hk.add h₂
  rw [startWave, forwardWave_lin ε (ε^p) hV h₃ hz, hzero, mul_zero, zero_add,
    forwardWave_add hk h₂ hz, Pi.add_apply, forwardWave_smul B _ hz]
  rfl

theorem startWave_excess (hp : 1 < p) (hε : 0 ≤ ε)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hk : ContDiffOn ℝ 2 (jetAdjust (fun y => |f y|^p)) (forwardDomain n))
    (hΦ : ContDiffOn ℝ 2 Φ (forwardDomain n)) (hz : z ∈ forwardDomain n)
    (hzero : forwardWave V z = 0) :
    let k := jetAdjust (fun y => |f y|^p)
    excess p (startWave V k Φ p B ε) z =
      ε^p*(forwardWave k z + B*forwardWave Φ z -
        |baseWave V f p ε z + B*ε^(p-1)*Φ z|^p) := by
  dsimp only
  rw [excess, startWave_operator hV hk hΦ hz hzero, startWave_factor hp hε, abs_mul,
    abs_of_nonneg hε, Real.mul_rpow hε (abs_nonneg _), mul_sub]

end Strauss.High.Grid
end
