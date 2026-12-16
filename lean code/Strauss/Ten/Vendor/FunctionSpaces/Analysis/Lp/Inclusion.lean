-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The inclusion `L_r ↪ L_p` for a finite measure

For a finite measure `μ` and `p ≤ r`, every element of `L_r(μ)` is also an element of
`L_p(μ)`, with

`‖f‖_p ≤ μ(Ω)^(1/p - 1/r) ‖f‖_r`

(Hölder's inequality, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`).  Mathlib has
this as an inclusion of additive subgroups of the space of a.e. classes (`Lp.antitone`), but
not as a map between the normed spaces `Lp E r μ` and `Lp E p μ`, which are different types.
This file provides that map, `MeasureTheory.Lp.inclusionOfExponentLe`, as a bounded linear
map; it is injective, and for a probability measure it has norm at most `1`.

The underlying linear map `MeasureTheory.Lp.inclusionOfExponentLeLinear` needs no `Fact (1 ≤ p)`,
so it serves every `0 < p ≤ r ≤ ∞`: it is injective, the inclusions compose, it keeps every
quasi-norm `eLpNorm · t μ`, and `MeasureTheory.Lp.topInclusion μ p` is the inclusion
`L_∞ ↪ L_p` of the essentially bounded functions. For `1 ≤ p` the two maps agree
(`MeasureTheory.Lp.inclusionOfExponentLe_apply`, by definition). A difference with an
essentially bounded function has the same quasi-norms in `L_p` and as a function,
`‖f - ι_{∞,p} a‖_t = ‖f - a‖_t` (`MeasureTheory.Lp.eLpNorm_sub_topInclusion`), and so has a
difference of two essentially bounded functions
(`MeasureTheory.Lp.eLpNorm_topInclusion_sub_topInclusion`). The exponent
`1/p - 1/r` of Hölder's inequality is nonnegative for every `0 < p ≤ r ≤ ∞`
(`ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`). For `1 ≤ p < ∞` the essentially bounded
functions are dense in `L_p` (`MeasureTheory.Lp.denseRange_topInclusion`).

Every embedding theorem between different `L_p` spaces is stated through these maps: "`f ∈ L_p`
lies in `L_r`" becomes "`f = inclusionOfExponentLe μ hpr g` for some `g ∈ L_r`" in the
Sobolev embeddings, for `1 ≤ p`, and "`f = inclusionOfExponentLeLinear μ hpr g` for some
`g ∈ L_r`" in the Besov embeddings, for every `0 < p`, where an essentially bounded approximant
`a` enters `L_p` as `topInclusion μ p a`.
-/

@[expose] public section

open scoped ENNReal

/-- **The exponent of Hölder's inequality between `L_r` and `L_p` is nonnegative**:
`0 ≤ 1/p - 1/r` for `0 < p ≤ r ≤ ∞`, with `1/∞ = 0`. So the constant `μ(Ω)^(1/p - 1/r)` of
Hölder's inequality `‖f‖_p ≤ μ(Ω)^(1/p - 1/r) ‖f‖_r` is finite for a finite measure `μ`. -/
theorem ENNReal.one_div_toReal_sub_one_div_toReal_nonneg {p r : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpr : p ≤ r) : 0 ≤ 1 / p.toReal - 1 / r.toReal := by
  rcases eq_or_ne r ∞ with rfl | hr
  · simp
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hr hpr))
    (ENNReal.toReal_mono hr hpr)

namespace MeasureTheory.Lp

variable {α E 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {p r : ℝ≥0∞}

section Linear

variable [IsFiniteMeasure μ]

/-- The inclusion `L_r → L_p` for `p ≤ r` and a finite measure, as a linear map. -/
noncomputable def inclusionOfExponentLeLinear (μ : Measure α) [IsFiniteMeasure μ] (hpr : p ≤ r) :
    Lp E r μ →ₗ[𝕜] Lp E p μ where
  toFun f := ((Lp.memLp f).mono_exponent hpr).toLp f
  map_add' f g := by
    ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_add, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
  map_smul' c f := by
    ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_smul, Lp.coeFn_smul, MemLp.coeFn_toLp]
    rfl

/-- The inclusion agrees with the function almost everywhere. -/
theorem coeFn_inclusionOfExponentLeLinear (hpr : p ≤ r) (f : Lp E r μ) :
    inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hpr f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpr)

/-- The identity case `p = r` of the inclusion, for every exponent `p`. -/
@[simp]
theorem inclusionOfExponentLeLinear_self (f : Lp E p μ) :
    inclusionOfExponentLeLinear (𝕜 := 𝕜) μ le_rfl f = f := by
  ext1; exact coeFn_inclusionOfExponentLeLinear le_rfl f

/-- The inclusion `L_r → L_p` is injective for all exponents `p ≤ r`: an `L_r` class is
determined by its `L_p` class. -/
theorem inclusionOfExponentLeLinear_injective (hpr : p ≤ r) :
    Function.Injective (inclusionOfExponentLeLinear (E := E) (𝕜 := 𝕜) μ hpr) := fun f g h => by
  ext
  have := congrArg (fun F : Lp E p μ => (F : α → E)) h
  filter_upwards [coeFn_inclusionOfExponentLeLinear (𝕜 := 𝕜) hpr f,
    coeFn_inclusionOfExponentLeLinear (𝕜 := 𝕜) hpr g] with x hf hg
  rw [← hf, ← hg]
  exact congrFun this x

/-- Two inclusions compose to an inclusion, `ι_{s,p} ∘ ι_{r,s} = ι_{r,p}` for all exponents
`p ≤ s ≤ r`. -/
theorem inclusionOfExponentLeLinear_comp {s : ℝ≥0∞} (hps : p ≤ s) (hsr : s ≤ r) (f : Lp E r μ) :
    inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hps (inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hsr f) =
      inclusionOfExponentLeLinear (𝕜 := 𝕜) μ (hps.trans hsr) f := by
  ext1
  filter_upwards [coeFn_inclusionOfExponentLeLinear (𝕜 := 𝕜) hps
      (inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hsr f),
    coeFn_inclusionOfExponentLeLinear (𝕜 := 𝕜) hsr f,
    coeFn_inclusionOfExponentLeLinear (𝕜 := 𝕜) (hps.trans hsr) f] with x h1 h2 h3
  rw [h1, h2, h3]

/-- The inclusion keeps every quasi-norm: `‖ι_{r,p} f‖_t = ‖f‖_t` for every exponent `t`, since
`ι_{r,p} f` and `f` agree almost everywhere. -/
theorem eLpNorm_inclusionOfExponentLeLinear (hpr : p ≤ r) (f : Lp E r μ) (t : ℝ≥0∞) :
    eLpNorm (inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hpr f) t μ = eLpNorm f t μ :=
  eLpNorm_congr_ae (coeFn_inclusionOfExponentLeLinear hpr f)

/-- The inclusion `L_∞ → L_p` of the essentially bounded functions, for every exponent `p` and a
finite measure `μ`, as a linear map: `ι_{∞,p}`. -/
noncomputable abbrev topInclusion (μ : Measure α) [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    Lp E ∞ μ →ₗ[𝕜] Lp E p μ :=
  inclusionOfExponentLeLinear μ le_top

/-- The inclusion `L_∞ → L_p` agrees with the function almost everywhere. -/
theorem coeFn_topInclusion (f : Lp E ∞ μ) : topInclusion (𝕜 := 𝕜) μ p f =ᵐ[μ] f :=
  coeFn_inclusionOfExponentLeLinear le_top f

/-- **The quasi-norms of a difference with an essentially bounded function**: for `f ∈ L_p` and
`a ∈ L_∞` on a finite measure space, `‖f - ι_{∞,p} a‖_t = ‖f - a‖_t` for every exponent `t`,
since `ι_{∞,p} a = a` almost everywhere. -/
theorem eLpNorm_sub_topInclusion (f : Lp E p μ) (a : Lp E ∞ μ) (t : ℝ≥0∞) :
    eLpNorm (⇑(f - topInclusion (𝕜 := 𝕜) μ p a)) t μ = eLpNorm (⇑f - ⇑a) t μ := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_sub f (topInclusion (𝕜 := 𝕜) μ p a),
    coeFn_topInclusion (𝕜 := 𝕜) (p := p) a] with x h1 h2
  rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

/-- **The quasi-norms of a difference of two essentially bounded functions**: for `a, b ∈ L_∞` on
a finite measure space, `‖ι_{∞,p} a - ι_{∞,p} b‖_t = ‖a - b‖_t` for all exponents `p` and `t`,
since `ι_{∞,p} a = a` and `ι_{∞,p} b = b` almost everywhere. -/
theorem eLpNorm_topInclusion_sub_topInclusion (a b : Lp E ∞ μ) (t : ℝ≥0∞) :
    eLpNorm (⇑(topInclusion (𝕜 := 𝕜) μ p a) - ⇑(topInclusion (𝕜 := 𝕜) μ p b)) t μ =
      eLpNorm (⇑a - ⇑b) t μ := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_topInclusion (𝕜 := 𝕜) (p := p) a,
    coeFn_topInclusion (𝕜 := 𝕜) (p := p) b] with x h1 h2
  rw [Pi.sub_apply, Pi.sub_apply, h1, h2]

/-- The inclusion `L_∞ → L_p` is injective, for every exponent `p`. -/
theorem topInclusion_injective : Function.Injective (topInclusion (E := E) (𝕜 := 𝕜) μ p) :=
  inclusionOfExponentLeLinear_injective le_top

/-- The inclusions of `L_∞` are compatible with the inclusions between the `L_p`:
`ι_{r,p} (ι_{∞,r} f) = ι_{∞,p} f` for all exponents `p ≤ r`. -/
theorem inclusionOfExponentLeLinear_topInclusion (hpr : p ≤ r) (f : Lp E ∞ μ) :
    inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hpr (topInclusion (𝕜 := 𝕜) μ r f) =
      topInclusion (𝕜 := 𝕜) μ p f :=
  inclusionOfExponentLeLinear_comp hpr le_top f

end Linear

/-- The constant `μ(Ω)^(1/p - 1/r)` of Hölder's inequality between `L_r` and `L_p`. -/
noncomputable def inclusionConst (μ : Measure α) (p r : ℝ≥0∞) : ℝ :=
  (μ Set.univ ^ (1 / p.toReal - 1 / r.toReal)).toReal

/-- The constant `μ(Ω)^(1/p - 1/r)` is nonnegative. -/
theorem inclusionConst_nonneg (μ : Measure α) (p r : ℝ≥0∞) : 0 ≤ inclusionConst μ p r :=
  ENNReal.toReal_nonneg

/-- For a probability measure the constant is `1`. -/
@[simp]
theorem inclusionConst_of_isProbabilityMeasure [IsProbabilityMeasure μ] (p r : ℝ≥0∞) :
    inclusionConst μ p r = 1 := by
  simp [inclusionConst]

variable [Fact (1 ≤ p)] [Fact (1 ≤ r)] [IsFiniteMeasure μ]

omit [Fact (1 ≤ r)] in
/-- Hölder's inequality: `‖f‖_p ≤ μ(Ω)^(1/p - 1/r) ‖f‖_r`. -/
theorem norm_inclusionOfExponentLeLinear_apply_le (hpr : p ≤ r) (f : Lp E r μ) :
    ‖inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hpr f‖ ≤ inclusionConst μ p r * ‖f‖ := by
  have hp : 1 ≤ p := Fact.out
  have hexp := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (zero_lt_one.trans_le hp).ne' hpr
  have hM : μ Set.univ ^ (1 / p.toReal - 1 / r.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_inclusionOfExponentLeLinear hpr f),
    inclusionConst, ← ENNReal.toReal_mul, mul_comm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hM)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpr (Lp.aestronglyMeasurable f))

/-- The **inclusion `L_r ↪ L_p`** for `p ≤ r` and a finite measure `μ`, as a bounded linear
map with `‖f‖_p ≤ μ(Ω)^(1/p - 1/r) ‖f‖_r`. -/
noncomputable def inclusionOfExponentLe (μ : Measure α) [IsFiniteMeasure μ] (hpr : p ≤ r) :
    Lp E r μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous (inclusionOfExponentLeLinear μ hpr) (inclusionConst μ p r)
    (norm_inclusionOfExponentLeLinear_apply_le hpr)

/-- The bounded inclusion and the linear inclusion agree: both send `f ∈ L_r` to its class in
`L_p`. -/
@[simp]
theorem inclusionOfExponentLe_apply (hpr : p ≤ r) (f : Lp E r μ) :
    inclusionOfExponentLe (𝕜 := 𝕜) μ hpr f = inclusionOfExponentLeLinear (𝕜 := 𝕜) μ hpr f :=
  rfl

/-- The inclusion agrees with the function almost everywhere:
`inclusionOfExponentLe μ hpr f = f` a.e. -/
theorem coeFn_inclusionOfExponentLe (hpr : p ≤ r) (f : Lp E r μ) :
    inclusionOfExponentLe (𝕜 := 𝕜) μ hpr f =ᵐ[μ] f :=
  coeFn_inclusionOfExponentLeLinear hpr f

/-- Hölder's inequality: `‖f‖_p ≤ μ(Ω)^(1/p - 1/r) ‖f‖_r`. -/
theorem norm_inclusionOfExponentLe_apply_le (hpr : p ≤ r) (f : Lp E r μ) :
    ‖inclusionOfExponentLe (𝕜 := 𝕜) μ hpr f‖ ≤ inclusionConst μ p r * ‖f‖ :=
  norm_inclusionOfExponentLeLinear_apply_le hpr f

/-- The inclusion has norm at most `μ(Ω)^(1/p - 1/r)`. -/
theorem norm_inclusionOfExponentLe_le (hpr : p ≤ r) :
    ‖(inclusionOfExponentLe (E := E) (𝕜 := 𝕜) μ hpr)‖ ≤ inclusionConst μ p r :=
  LinearMap.mkContinuous_norm_le _ (inclusionConst_nonneg μ p r) _

/-- For a probability measure the inclusion is a contraction. -/
theorem norm_inclusionOfExponentLe_apply_le_of_prob [IsProbabilityMeasure μ] (hpr : p ≤ r)
    (f : Lp E r μ) : ‖inclusionOfExponentLe (𝕜 := 𝕜) μ hpr f‖ ≤ ‖f‖ := by
  simpa using norm_inclusionOfExponentLe_apply_le (𝕜 := 𝕜) hpr f

/-- The inclusion is injective: an `L_r` class is determined by its `L_p` class. -/
theorem inclusionOfExponentLe_injective (hpr : p ≤ r) :
    Function.Injective (inclusionOfExponentLe (E := E) (𝕜 := 𝕜) μ hpr) :=
  inclusionOfExponentLeLinear_injective hpr

/-- The identity case `p = r`. -/
theorem inclusionOfExponentLe_self (f : Lp E p μ) :
    inclusionOfExponentLe (𝕜 := 𝕜) μ le_rfl f = f :=
  inclusionOfExponentLeLinear_self f

/-- Two inclusions compose to an inclusion. -/
theorem inclusionOfExponentLe_comp {s : ℝ≥0∞} [Fact (1 ≤ s)] (hps : p ≤ s) (hsr : s ≤ r)
    (f : Lp E r μ) :
    inclusionOfExponentLe (𝕜 := 𝕜) μ hps (inclusionOfExponentLe (𝕜 := 𝕜) μ hsr f) =
      inclusionOfExponentLe (𝕜 := 𝕜) μ (hps.trans hsr) f :=
  inclusionOfExponentLeLinear_comp hps hsr f

omit [Fact (1 ≤ r)] in
/-- **The essentially bounded functions are dense in `L_p`** for `1 ≤ p < ∞` and a finite
measure: the range of the inclusion `ι_{∞,p} : L_∞ ↪ L_p` is dense. Every simple function in
`L_p` is bounded, hence the class of an element of `L_∞`, and the simple functions are dense
(Mathlib's `MeasureTheory.Lp.simpleFunc.denseRange`). -/
theorem denseRange_topInclusion (hp : p ≠ ∞) :
    DenseRange (topInclusion (E := E) (𝕜 := 𝕜) μ p) := by
  refine Dense.mono ?_ (Lp.simpleFunc.denseRange (E := E) (μ := μ) hp)
  rintro _ ⟨g, rfl⟩
  set s := Lp.simpleFunc.toSimpleFunc g
  refine ⟨(SimpleFunc.memLp_top s μ).toLp s, ?_⟩
  ext1
  filter_upwards [coeFn_topInclusion (𝕜 := 𝕜) (p := p) ((SimpleFunc.memLp_top s μ).toLp s),
    MemLp.coeFn_toLp (SimpleFunc.memLp_top s μ), Lp.simpleFunc.toSimpleFunc_eq_toFun g]
    with x h1 h2 h3
  rw [h1, h2, h3]

end MeasureTheory.Lp
