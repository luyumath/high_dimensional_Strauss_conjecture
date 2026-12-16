module

public import Strauss.High.BarrierIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choice of the coefficient and the time-independent smallness threshold. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem start_coefficient {D : ℝ} (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ D+2 ≤ 3/2 * B :=
  ⟨D+2, by linarith, by linarith⟩

theorem start_threshold (hp : 1 < p) {C B : ℝ} (hC : 1 ≤ C) (hB : 0 < B) :
    let δ := min 1 ((2*C*B)^((-1:ℝ)/(p-1)))
    0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ,
      let β := B*ε^(p-1)
      ε ∈ Ioc (0:ℝ) 1 ∧ 0 < β ∧ β ≤ 1/(2*C) ∧ 1/(2*C) ≤ 1 ∧ C*(β+β^p) ≤ 1 := by
  have hC₀ : 0 < C := by linarith
  have hs : 0 < p-1 := sub_pos.mpr hp
  intro δ
  refine ⟨by unfold δ; positivity, ?_⟩
  intro ε hε β
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hε.2
  have hε₀ := hε.1
  have hβ : 0 < β := by unfold β; positivity
  have hu := Real.rpow_le_rpow hε₀.le h2.le hs.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2*C*B), div_mul_cancel₀ _ hs.ne',
    Real.rpow_neg_one] at hu
  have hβ' : β ≤ 1/(2*C) := by
    refine (mul_le_mul_of_nonneg_left hu hB.le).trans_eq ?_
    field_simp
  have hq : 1/(2*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hpβ := Real.rpow_le_self_of_le_one hβ.le (hβ'.trans hq) hp.le
  refine ⟨⟨hε₀,h1.le⟩,hβ,hβ',hq,?_⟩
  calc
    C*(β+β^p) ≤ C*(1/(2*C)+1/(2*C)) :=
      mul_le_mul_of_nonneg_left (add_le_add hβ' (hpβ.trans hβ')) hC₀.le
    _ = 1 := by field_simp; ring

theorem barrier_error_sign {B D ψ d k v w : ℝ}
    (hB : 0 < B) (hD : D+2 ≤ 3/2 * B) (hψ : 0 ≤ ψ)
    (hw : 3/2*ψ ≤ w) (he : |k-v| ≤ D*ψ) (hd : |d-v| ≤ ψ) :
    ψ ≤ k+B*w-d := by
  have h₁ := (abs_le.mp he).1
  have h₂ := (abs_le.mp hd).2
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hw hB.le, mul_le_mul_of_nonneg_right hD hψ]

end Strauss.High.Grid
end
