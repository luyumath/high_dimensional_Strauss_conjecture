module

public import Strauss.High.Polar
public import Strauss.High.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scaling the two spatial profile integrals in Section 3.3. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

variable {n : ℕ} {k l : ℝ}

theorem scale_profile (k : ℝ) (hl : 0 < l) (x : Space n) :
    (l^2 + ‖x‖^2)^(-k/2) = l^(-k) * profile k ‖l⁻¹ • x‖ := by
  have hid : l^2 + ‖x‖^2 = l^2 * (1 + ‖l⁻¹ • x‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
    field_simp
  rw [hid, Real.mul_rpow (sq_nonneg l) (by positivity), ← Real.rpow_natCast_mul hl.le,
    show (↑(2 : ℕ) : ℝ) * (-k/2) = -k by norm_num; ring]
  rfl

theorem scale_integral (hn : 0 < n) (hk : (n : ℝ) < k) (hl : 0 < l) :
    Integrable (fun x : Space n => (l^2 + ‖x‖^2)^(-k/2)) ∧
    (∫ x : Space n, (l^2 + ‖x‖^2)^(-k/2)) =
      l^((n : ℝ)-k) * (∫ x : Space n, profile k ‖x‖) ∧
    (∫ x : Space n, (l^2 + ‖x‖^2)^(-k/2)) ≤
      Reuse.unitSphereArea n * l^((n : ℝ)-k) * (1 / (n : ℝ) + 1 / (k-n)) := by
  obtain ⟨hi,hu⟩ := profile_integral hn hk
  have he : (∫ x : Space n, (l^2 + ‖x‖^2)^(-k/2)) =
      l^((n : ℝ)-k) * (∫ x : Space n, profile k ‖x‖) := by
    simp_rw [scale_profile k hl]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x : Space n => profile k ‖x‖) hl.le, smul_eq_mul,
      sub_eq_add_neg, Real.rpow_add hl, Real.rpow_natCast]
    simp only [Space,finrank_euclideanSpace_fin]
    ring
  refine ⟨?_,he,he.trans_le ?_⟩
  · simp_rw [scale_profile k hl]
    exact (hi.comp_smul (inv_ne_zero hl.ne')).const_mul _
  · exact (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hl.le _)).trans_eq (by ring)

end Strauss.High.Grid
end
