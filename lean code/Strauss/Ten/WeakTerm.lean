module

public import Strauss.Ten.CylinderLocal
public import Strauss.Ten.RealWeak

/-! Testing the actual nonlinear solution against a full-space test, with both initial terms in (1.3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {u ψ : ℝ × Space 10 → ℝ} {f g : Space 10 → ℝ} {ε : ℝ}

def weakTerm (p : ℝ) (u ψ : ℝ × Space 10 → ℝ) (z : ℝ × Space 10) : ℝ :=
  u z * testBox ψ z - absPower p (u z) * ψ z

theorem weakTerm_integrable {p : ℝ} (hp : 1 ≤ p) (hu : Measurable u)
    (hb : ∀ T > 0, ∀ R > 0, cylinderMass p u T R < ⊤)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (weakTerm p u ψ) (spaceTimeMeasure 10) := by
  obtain ⟨hv,hg⟩ := cylinder_local hp hu hb
  exact (hv.integrable_smul_right_of_hasCompactSupport (testBox_smooth hψ).continuous
    (testBox_compact hc)).sub (hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hc)

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {h k a b : L2 10} {v : TenPath p h₂ h₃}

theorem integral_cylinder (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hu : RealSections u (iterateField p h₂ h₃ h k v)) (T R : ℝ) :
    cylinderMass p u T R < ⊤ := by
  obtain ⟨hi,he,_⟩ := integral_forcing p h₂ h₃ hv
  have h' := cylinder_bound (zero_le_two.trans h₂) hu he
    (integrable_of_integrableHs (ten_s_pos p h₂ h₃).le hi) T R
  exact h'.1.trans_lt h'.2

theorem integral_weak (hh : HasLap h a) (hk : HasLap k b)
    (hf : ∀ᵐ x ∂volume, (h x).re = ε * f x) (hg : ∀ᵐ x ∂volume, (k x).re = ε * g x)
    (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hu : RealSections u (iterateField p h₂ h₃ h k v))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (weakTerm p u ψ) (spaceTimeMeasure 10) ∧
    (∫ t, ∫ x, u (t,x) * testBox ψ (t,x) - absPower p (u (t,x)) * ψ (t,x) ∂volume ∂timeMeasure) =
      ε * ∫ x, g x * ψ (0,x) - f x * testDt ψ (0,x) := by
  refine ⟨weakTerm_integrable (one_le_two.trans h₂) hu.1
    (fun T _ R _ ↦ integral_cylinder p h₂ h₃ hv hu T R) hψ hc,?_⟩
  obtain ⟨hi,he,_⟩ := integral_forcing p h₂ h₃ hv
  refine (real_weak_integral (u := fun t x ↦ u (t,x))
    (G := fun t x ↦ absPower p (u (t,x))) hψ hc
    (ten_s_pos p h₂ h₃).le hh hk hf hg hi ?_ ?_).2.2
  · have ht : ∀ᵐ t ∂forwardTime, 0 ≤ t := ae_restrict_mem measurableSet_Ici
    filter_upwards [ht] with t ht'
    rw [← integral_equation p h₂ h₃ h k v t]
    filter_upwards [hu.2 t ht'] with x hx
    exact congrArg Complex.re hx.symm
  · filter_upwards [hu.power_ae he] with t ht
    filter_upwards [ht] with x hx
    rw [hx,Complex.ofReal_re]

theorem weakTerm_fubini {q : ℝ} (hi : Integrable (weakTerm q u ψ) (spaceTimeMeasure 10)) :
    (∫ z, weakTerm q u ψ z ∂spaceTimeMeasure 10) =
    ∫ t, ∫ x, u (t,x) * testBox ψ (t,x) - absPower q (u (t,x)) * ψ (t,x) ∂volume ∂timeMeasure :=
  integral_prod (μ := forwardTime) (ν := volume) (weakTerm q u ψ) hi

end Strauss.Ten
