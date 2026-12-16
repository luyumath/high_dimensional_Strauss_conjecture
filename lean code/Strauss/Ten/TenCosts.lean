module

public import Strauss.Ten.LinearSum
public import Strauss.Ten.TenDiff

/-! Choose the three constants before the data and enlarge them to be at least one. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


def tenC₀ := (linear_bounds p h₂ h₃).choose
def tenC₁ := max (tenForce p h₂ h₃).choose 1
def tenC₂ := max (tenDiff p h₂ h₃).choose 1

theorem tenC₀_ge : 1 ≤ tenC₀ p h₂ h₃ := (linear_bounds p h₂ h₃).choose_spec.1
theorem tenC₁_ge : 1 ≤ tenC₁ p h₂ h₃ := le_max_right _ _
theorem tenC₂_ge : 1 ≤ tenC₂ p h₂ h₃ := le_max_right _ _

theorem tenC₀_pos : 0 < tenC₀ p h₂ h₃ := zero_lt_one.trans_le (tenC₀_ge p h₂ h₃)
theorem tenC₁_pos : 0 < tenC₁ p h₂ h₃ := zero_lt_one.trans_le (tenC₁_ge p h₂ h₃)
theorem tenC₂_pos : 0 < tenC₂ p h₂ h₃ := zero_lt_one.trans_le (tenC₂_ge p h₂ h₃)

theorem ten_high : HighBound p h₂ h₃ (tenC₀ p h₂ h₃) :=
  (linear_bounds p h₂ h₃).choose_spec.2.1

theorem ten_low : LowBound p h₂ h₃ (tenC₀ p h₂ h₃) :=
  (linear_bounds p h₂ h₃).choose_spec.2.2

variable {v w : TenPath p h₂ h₃}

theorem ten_force (hv : InTenBesov p h₂ h₃ v μ) (hr : realPath v μ) :
    IntegrableHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ∧
      timeHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ≤
        ENNReal.ofReal (tenC₁ p h₂ h₃) * pathSize p h₂ h₃ v μ ^ p := by
  obtain ⟨hm,he⟩ := (tenForce p h₂ h₃).choose_spec.2 μ v hv hr
  exact ⟨hm,he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩

theorem ten_diff (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ) :
    eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 μ ≤
      ENNReal.ofReal (tenC₂ p h₂ h₃) * (pathSize p h₂ h₃ v μ + pathSize p h₂ h₃ w μ) ^ (p-1) *
        eLpNorm (v-w) (ENNReal.ofReal p) μ :=
  ((tenDiff p h₂ h₃).choose_spec.2 μ v w hv hw).trans
    (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _)

end Strauss.Ten
