module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Vague convergence of locally finite positive measures on the plane.
Nonnegative, compactly supported continuous tests can be evaluated
through their Laplace coordinates in the unit interval. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson

noncomputable section

/-- A nonnegative, continuous, compactly supported real test on the plane. -/
abbrev PlanarLaplaceTest := {f : C_c(ℂ, ℝ) // 0≤f}

namespace PlanarLaplaceTest

instance : Zero PlanarLaplaceTest := ⟨⟨0,le_rfl⟩⟩

instance : Add PlanarLaplaceTest :=
  ⟨fun f g ↦ ⟨f.val+g.val,add_nonneg f.property g.property⟩⟩

end PlanarLaplaceTest

/-- The underlying state space for the eigenvalue counting measures. -/
structure PlanarVagueMeasure where
  measure : Measure ℂ
  locallyFinite : IsLocallyFiniteMeasure measure

namespace PlanarVagueMeasure

instance (μ : PlanarVagueMeasure) : IsLocallyFiniteMeasure μ.measure := μ.locallyFinite

noncomputable def testIntegral (f : C_c(ℂ, ℝ)) (μ : PlanarVagueMeasure) : ℝ :=
  ∫ z, f z ∂μ.measure

theorem testIntegral_nonneg (f : PlanarLaplaceTest) (μ : PlanarVagueMeasure) :
    0≤testIntegral f.val μ := integral_nonneg f.property

noncomputable def laplace (μ : PlanarVagueMeasure) (f : PlanarLaplaceTest) : Set.Icc (0:ℝ) 1 :=
  ⟨Real.exp (-testIntegral f.val μ), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testIntegral_nonneg f μ))⟩

instance : TopologicalSpace PlanarVagueMeasure := TopologicalSpace.induced laplace inferInstance

instance : MeasurableSpace PlanarVagueMeasure := borel _

instance : BorelSpace PlanarVagueMeasure := ⟨rfl⟩

theorem isInducing_laplace : Topology.IsInducing laplace := ⟨rfl⟩

theorem continuous_laplace : Continuous laplace := isInducing_laplace.continuous

@[simp] theorem laplace_zero (μ : PlanarVagueMeasure) : (laplace μ 0 : ℝ)=1 := by
  change Real.exp (-(∫ z : ℂ,(0:C_c(ℂ, ℝ)) z ∂μ.measure))=1
  simp

@[simp] theorem laplace_add (μ : PlanarVagueMeasure) (f g : PlanarLaplaceTest) :
    (laplace μ (f+g) : ℝ)=(laplace μ f : ℝ)*(laplace μ g : ℝ) := by
  change Real.exp (-(∫ z,f.val z+g.val z ∂μ.measure)) = _
  rw [integral_add f.val.integrable g.val.integrable,neg_add,Real.exp_add]
  rfl

theorem testIntegral_eq_neg_log (f : PlanarLaplaceTest) (μ : PlanarVagueMeasure) :
    testIntegral f.val μ = -Real.log (laplace μ f : ℝ) := by
  change _ = -Real.log (Real.exp (-testIntegral f.val μ))
  rw [Real.log_exp,neg_neg]

theorem continuous_testIntegral_nonneg (f : PlanarLaplaceTest) :
    Continuous (testIntegral f.val) := by
  have h : Continuous (fun μ ↦ (laplace μ f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  have h₀ (μ : PlanarVagueMeasure) : (laplace μ f : ℝ)≠0 := (Real.exp_pos _).ne'
  rw [show testIntegral f.val=(fun μ ↦ -Real.log (laplace μ f : ℝ)) from funext (testIntegral_eq_neg_log f)]
  exact (h.log h₀).neg

theorem testIntegral_eq_pos_sub_neg (f : C_c(ℂ, ℝ)) (μ : PlanarVagueMeasure) :
    testIntegral f μ = testIntegral (f⊔0) μ-testIntegral (-f⊔0) μ := by
  unfold testIntegral
  rw [← integral_sub (f⊔0).integrable (-f⊔0).integrable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    change f z=max (f z) 0-max (-f z) 0
    rcases le_total (f z) 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),sub_neg_eq_add,zero_add]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

/-- The Laplace-coordinate topology makes all vague test integrals continuous. -/
theorem continuous_testIntegral (f : C_c(ℂ, ℝ)) : Continuous (testIntegral f) := by
  rw [show testIntegral f=fun μ ↦ testIntegral (f⊔0) μ-testIntegral (-f⊔0) μ from
    funext (testIntegral_eq_pos_sub_neg f)]
  exact (continuous_testIntegral_nonneg ⟨f⊔0,le_sup_right⟩).sub
    (continuous_testIntegral_nonneg ⟨-f⊔0,le_sup_right⟩)

/-- The vague topology is the initial topology for the compactly
supported test integrals. -/
theorem continuous_iff_testIntegral {Ω : Type*} [TopologicalSpace Ω] {X : Ω → PlanarVagueMeasure} :
    Continuous X ↔ ∀ f : C_c(ℂ, ℝ), Continuous (testIntegral f ∘ X) := by
  refine ⟨fun h f ↦ (continuous_testIntegral f).comp h,fun h ↦ ?_⟩
  apply isInducing_laplace.continuous_iff.mpr
  apply continuous_pi
  intro f
  exact ((Real.continuous_exp.comp (h f.val).neg).subtype_mk _)

theorem injective_laplace : Function.Injective laplace := by
  intro μ ν h
  have hEq (f : PlanarLaplaceTest) : testIntegral f.val μ=testIntegral f.val ν := by
    rw [testIntegral_eq_neg_log f μ,testIntegral_eq_neg_log f ν,h]
  have hm : μ.measure=ν.measure := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change testIntegral f μ=testIntegral f ν
    rw [testIntegral_eq_pos_sub_neg f μ,testIntegral_eq_pos_sub_neg f ν,
      hEq ⟨f⊔0,le_sup_right⟩,hEq ⟨-f⊔0,le_sup_right⟩]
  cases μ
  cases ν
  cases hm
  rfl

/-- The finite counting measure of a labeled configuration, with multiplicity. -/
noncomputable def ofFinite {I : Type*} [Fintype I] (x : I → ℂ) : PlanarVagueMeasure where
  measure := ∑ i, Measure.dirac (x i)
  locallyFinite := inferInstance

@[simp] theorem testIntegral_ofFinite {I : Type*} [Fintype I] (x : I → ℂ) (f : C_c(ℂ, ℝ)) :
    testIntegral f (ofFinite x)=∑ i,f (x i) := by
  unfold testIntegral ofFinite
  rw [integral_finsetSum_measure]
  · exact Finset.sum_congr rfl (fun i _ ↦ integral_dirac f (x i))
  · intro i _
    exact f.integrable

theorem continuous_ofFinite {I : Type*} [Fintype I] : Continuous (ofFinite (I:=I)) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun x : I → ℂ ↦ testIntegral f (ofFinite x))
  simp_rw [testIntegral_ofFinite]
  exact continuous_finsetSum _ (fun i _ ↦ f.continuous.comp (continuous_apply i))

end PlanarVagueMeasure

end

end NHBandPoisson
