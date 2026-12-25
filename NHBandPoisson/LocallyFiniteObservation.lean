module

public import NHBandPoisson.CompactLaplaceCoordinates
public import NHBandPoisson.FiniteObservationAtoms
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Vague observations on a locally compact space, with compactly
supported Laplace tests and their weak-convergence criterion. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology CompactlySupported

namespace NHBandPoisson

/-- A nonnegative, continuous, compactly supported real test. -/
abbrev CompactLaplaceTest (X : Type*) [TopologicalSpace X] := {f : C_c(X, ℝ) // 0≤f}

namespace CompactLaplaceTest

variable {X : Type*} [TopologicalSpace X]

instance : Zero (CompactLaplaceTest X) := ⟨⟨0,le_rfl⟩⟩

instance : Add (CompactLaplaceTest X) :=
  ⟨fun f g ↦ ⟨f.val+g.val,add_nonneg f.property g.property⟩⟩

end CompactLaplaceTest

/-- Locally finite measures with the Borel structure from the vague topology. -/
structure LocallyFiniteBorelObservation (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  measure : Measure X
  locallyFinite : IsLocallyFiniteMeasure measure

namespace LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

instance (μ : LocallyFiniteBorelObservation X) : IsLocallyFiniteMeasure μ.measure := μ.locallyFinite

noncomputable def testIntegral (f : C_c(X, ℝ)) (μ : LocallyFiniteBorelObservation X) : ℝ :=
  ∫ z, f z ∂μ.measure

theorem testIntegral_nonneg (f : CompactLaplaceTest X) (μ : LocallyFiniteBorelObservation X) :
    0≤testIntegral f.val μ := integral_nonneg f.property

noncomputable def laplace (μ : LocallyFiniteBorelObservation X) (f : CompactLaplaceTest X) : Set.Icc (0:ℝ) 1 :=
  ⟨Real.exp (-testIntegral f.val μ), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testIntegral_nonneg f μ))⟩

instance : TopologicalSpace (LocallyFiniteBorelObservation X) := TopologicalSpace.induced laplace inferInstance

instance : MeasurableSpace (LocallyFiniteBorelObservation X) := borel _

instance : BorelSpace (LocallyFiniteBorelObservation X) := ⟨rfl⟩

theorem isInducing_laplace : Topology.IsInducing (laplace (X:=X)) := ⟨rfl⟩

theorem continuous_laplace : Continuous (laplace (X:=X)) := isInducing_laplace.continuous

@[simp] theorem laplace_zero (μ : LocallyFiniteBorelObservation X) : (laplace μ 0 : ℝ)=1 := by
  change Real.exp (-(∫ z : X,(0:C_c(X, ℝ)) z ∂μ.measure))=1
  simp

@[simp] theorem laplace_add (μ : LocallyFiniteBorelObservation X) (f g : CompactLaplaceTest X) :
    (laplace μ (f+g) : ℝ)=(laplace μ f : ℝ)*(laplace μ g : ℝ) := by
  change Real.exp (-(∫ z,f.val z+g.val z ∂μ.measure)) = _
  rw [integral_add f.val.integrable g.val.integrable,neg_add,Real.exp_add]
  rfl

theorem testIntegral_eq_neg_log (f : CompactLaplaceTest X) (μ : LocallyFiniteBorelObservation X) :
    testIntegral f.val μ = -Real.log (laplace μ f : ℝ) := by
  change _ = -Real.log (Real.exp (-testIntegral f.val μ))
  rw [Real.log_exp,neg_neg]

theorem continuous_testIntegral_nonneg (f : CompactLaplaceTest X) :
    Continuous (testIntegral f.val) := by
  have h : Continuous (fun μ ↦ (laplace μ f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  have h₀ (μ : LocallyFiniteBorelObservation X) : (laplace μ f : ℝ)≠0 := (Real.exp_pos _).ne'
  rw [show testIntegral f.val=(fun μ ↦ -Real.log (laplace μ f : ℝ)) from funext (testIntegral_eq_neg_log f)]
  exact (h.log h₀).neg

theorem testIntegral_eq_pos_sub_neg (f : C_c(X, ℝ)) (μ : LocallyFiniteBorelObservation X) :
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
theorem continuous_testIntegral (f : C_c(X, ℝ)) : Continuous (testIntegral f) := by
  rw [show testIntegral f=fun μ ↦ testIntegral (f⊔0) μ-testIntegral (-f⊔0) μ from
    funext (testIntegral_eq_pos_sub_neg f)]
  exact (continuous_testIntegral_nonneg ⟨f⊔0,le_sup_right⟩).sub
    (continuous_testIntegral_nonneg ⟨-f⊔0,le_sup_right⟩)

/-- The vague topology is the initial topology for the compactly
supported test integrals. -/
theorem continuous_iff_testIntegral {Ω : Type*} [TopologicalSpace Ω] {Y : Ω → LocallyFiniteBorelObservation X} :
    Continuous Y ↔ ∀ f : C_c(X, ℝ), Continuous (testIntegral f ∘ Y) := by
  refine ⟨fun h f ↦ (continuous_testIntegral f).comp h,fun h ↦ ?_⟩
  apply isInducing_laplace.continuous_iff.mpr
  apply continuous_pi
  intro f
  exact ((Real.continuous_exp.comp (h f.val).neg).subtype_mk _)

theorem injective_laplace [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] : Function.Injective (laplace (X:=X)) := by
  intro μ ν h
  have hEq (f : CompactLaplaceTest X) : testIntegral f.val μ=testIntegral f.val ν := by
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

instance [T2Space X] [LocallyCompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] :
    T2Space (LocallyFiniteBorelObservation X) :=
  (show IsEmbedding (laplace (X:=X)) from ⟨isInducing_laplace,injective_laplace⟩).t2Space

theorem ext_measure {μ ν : LocallyFiniteBorelObservation X} (h : μ.measure=ν.measure) : μ=ν := by
  cases μ
  cases ν
  cases h
  rfl

def finite (μ : FiniteBorelObservation X) : LocallyFiniteBorelObservation X :=
  ⟨(μ.finiteMeasure:Measure X),inferInstance⟩

theorem testIntegral_finite_ofAtoms [T1Space X] {I : Type*} (S : Finset I) (x : I→X) (f : C_c(X,ℝ)) :
    testIntegral f (finite (FiniteBorelObservation.ofAtoms S x))=∑ i∈S,f (x i) :=
  FiniteBorelObservation.integral_ofAtoms S x f

theorem continuous_finite_ofAtoms [T1Space X] {I : Type*} (S : Finset I) :
    Continuous (fun x : I→X ↦ finite (FiniteBorelObservation.ofAtoms S x)) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun x : I→X ↦ testIntegral f (finite (FiniteBorelObservation.ofAtoms S x)))
  simp_rw [testIntegral_finite_ofAtoms]
  exact continuous_finsetSum S (fun i _ ↦ f.continuous.comp (continuous_apply i))

theorem tendsto_of_laplace [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    {μ : ProbabilityMeasure (LocallyFiniteBorelObservation X)}
    {μs : ℕ→ProbabilityMeasure (LocallyFiniteBorelObservation X)}
    (hμ : (μ:Measure (LocallyFiniteBorelObservation X)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : CompactLaplaceTest X,Tendsto (fun n ↦ ∫ q,(laplace q f:ℝ) ∂μs n)
      atTop (𝓝 (∫ q,(laplace q f:ℝ) ∂μ))) : Tendsto μs atTop (𝓝 μ) :=
  tendsto_of_laplaceCoordinates laplace ⟨isInducing_laplace,injective_laplace⟩ laplace_zero laplace_add hμ h

end LocallyFiniteBorelObservation

end NHBandPoisson
