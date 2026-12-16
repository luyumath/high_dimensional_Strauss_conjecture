module

public import Strauss.Ten.ZeroData

/-! The integral equation (5.17). Its solution class has no bound on the norm. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

def PowerOf (U F : ℝ → L2 10) (μ : Measure ℝ) : Prop :=
  ∀ᵐ t ∂μ, ⇑(F t) =ᵐ[volume] powerValue p ∘ ⇑(U t)

def IsIntegralPath (h k : L2 10) (v : TenPath p h₂ h₃) (μ : Measure ℝ) : Prop :=
  InTenBesov p h₂ h₃ v μ ∧ realPath v μ ∧
    Represents μ v (iterateField p h₂ h₃ h k v)

variable {v : TenPath p h₂ h₃} {h k : L2 10} {U : ℝ → L2 10}

theorem represents_force (hv : InTenBesov p h₂ h₃ v μ) (he : Represents μ v U) :
    PowerOf p U (pathForce p h₂ h₃ v) μ := by
  filter_upwards [pathForce_ae p h₂ h₃ hv,he] with t ht he'
  exact ht.trans (he'.mono fun _ hx ↦ congrArg (powerValue p) hx)

theorem integral_forcing (hv : IsIntegralPath p h₂ h₃ h k v μ) :
    IntegrableHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ∧
    PowerOf p (iterateField p h₂ h₃ h k v) (pathForce p h₂ h₃ v) μ ∧
    timeHs (s p h₂ h₃) (pathForce p h₂ h₃ v) μ ≤
      ENNReal.ofReal (tenC₁ p h₂ h₃) * pathSize p h₂ h₃ v μ ^ p := by
  obtain ⟨hi,hn⟩ := ten_force p h₂ h₃ hv.1 hv.2.1
  exact ⟨hi,represents_force p h₂ h₃ hv.1 hv.2.2,hn⟩

theorem integral_field_real (hr : AEReal (⇑h)) (hr' : AEReal (⇑k))
    (hv : IsIntegralPath p h₂ h₃ h k v forwardTime) {t : ℝ} (ht : 0 ≤ t) :
    AEReal (⇑(iterateField p h₂ h₃ h k v t)) := by
  have hF := integrable_of_integrableHs (ten_s_pos p h₂ h₃).le
    (integral_forcing p h₂ h₃ hv).1
  rw [iterateField,linearField_eq,Pi.add_apply]
  exact AEReal_add (wave_aeReal ht hr hr')
    (duhamel_aeReal hF (pathForce_real p h₂ h₃ hv.1) ht)

theorem integral_equation (h k : L2 10) (v : TenPath p h₂ h₃) (t : ℝ) :
    iterateField p h₂ h₃ h k v t =
      wave t h k + duhamel (pathForce p h₂ h₃ v) t := by
  rw [iterateField,linearField_eq,Pi.add_apply]

end Strauss.Ten
