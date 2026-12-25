module

public import NHBandPoisson.CompactTestLawConvergence

/-! A finite measure is viewed with its weak topology and Borel
measurable space. The Laplace tests determine weak laws. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

/-- A finite measure with the Borel measurable structure from its weak topology. -/
structure FiniteBorelObservation (X : Type*) [MeasurableSpace X] where
  finiteMeasure : FiniteMeasure X

namespace FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

instance : TopologicalSpace (FiniteBorelObservation X) :=
  TopologicalSpace.induced finiteMeasure inferInstance

instance : MeasurableSpace (FiniteBorelObservation X) := borel _

instance : BorelSpace (FiniteBorelObservation X) := ⟨rfl⟩

theorem isEmbedding_finiteMeasure : IsEmbedding (finiteMeasure : FiniteBorelObservation X→FiniteMeasure X) :=
  ⟨⟨rfl⟩,fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl⟩

instance [HasOuterApproxClosed X] : T2Space (FiniteBorelObservation X) :=
  isEmbedding_finiteMeasure.t2Space

abbrev Test (X : Type*) [TopologicalSpace X] := BoundedContinuousFunction X ℝ≥0

def laplace (μ : FiniteBorelObservation X) (f : Test X) : Icc (0:ℝ) 1 :=
  ⟨Real.exp (-((μ.finiteMeasure.testAgainstNN f):ℝ)),(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))⟩

theorem laplace_coe_eq_exp_integral (μ : FiniteBorelObservation X) (f : Test X) :
    (laplace μ f:ℝ)=Real.exp (-(∫ x,(f x:ℝ) ∂(μ.finiteMeasure:Measure X))) := by
  change Real.exp (-((∫⁻ x,f x ∂(μ.finiteMeasure:Measure X)).toReal))=_
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]

omit [BorelSpace X] in
@[simp] theorem laplace_zero (μ : FiniteBorelObservation X) : (laplace μ 0:ℝ)=1 := by
  simp [laplace,FiniteMeasure.testAgainstNN_zero]

theorem laplace_add (μ : FiniteBorelObservation X) (f g : Test X) :
    (laplace μ (f+g):ℝ)=(laplace μ f:ℝ)*(laplace μ g:ℝ) := by
  simp [laplace,FiniteMeasure.testAgainstNN_add,Real.exp_add,mul_comm]

theorem continuous_laplace : Continuous (laplace : FiniteBorelObservation X→Test X→Icc (0:ℝ) 1) := by
  apply continuous_pi
  intro f
  refine (Real.continuous_exp.comp (Continuous.neg ?_)).subtype_mk _
  exact NNReal.continuous_coe.comp ((FiniteMeasure.continuous_testAgainstNN_eval f).comp
    isEmbedding_finiteMeasure.continuous)

theorem isInducing_laplace : IsInducing (laplace : FiniteBorelObservation X→Test X→Icc (0:ℝ) 1) := by
  apply isInducing_iff_nhds.mpr
  intro μ
  refine le_antisymm (continuous_laplace.tendsto μ).le_comap ?_
  let G := comap laplace (𝓝 (laplace μ))
  have hT : Tendsto laplace G (𝓝 (laplace μ)) := tendsto_comap
  have hμ : Tendsto (fun p : FiniteBorelObservation X ↦ p.finiteMeasure) G (𝓝 μ.finiteMeasure) := by
    apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
    intro f
    have hE : Continuous (fun q : Test X → Icc (0:ℝ) 1 ↦ (q f:ℝ)) :=
      continuous_subtype_val.comp (continuous_apply f)
    have H₁ : Tendsto (fun p : FiniteBorelObservation X ↦ (laplace p f:ℝ)) G (𝓝 (laplace μ f:ℝ)) :=
      (hE.tendsto (laplace μ)).comp hT
    have H₂ := (H₁.log (Real.exp_pos _).ne').neg
    apply NNReal.tendsto_coe.mp
    simpa only [laplace,Real.log_exp,neg_neg] using H₂
  exact tendsto_id'.mp ((isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff (f:=id)).mpr hμ)

theorem isEmbedding_laplace [HasOuterApproxClosed X] :
    IsEmbedding (laplace : FiniteBorelObservation X→Test X→Icc (0:ℝ) 1) :=
  isEmbedding_iff_isInducing.mpr isInducing_laplace

private def compactRange (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    Set (Test X → Icc (0:ℝ) 1) := closure (range laplace)

private instance : CompactSpace (compactRange X) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private def compactLaplace (q : FiniteBorelObservation X) : compactRange X :=
  ⟨laplace q,subset_closure (mem_range_self q)⟩

private theorem isEmbedding_compactLaplace [HasOuterApproxClosed X] :
    IsEmbedding (compactLaplace (X:=X)) := by
  exact ⟨(IsInducing.of_comp_iff (f:=compactLaplace) IsInducing.subtypeVal).mp isInducing_laplace,
    fun _ _ he ↦ isEmbedding_laplace.injective (congrArg Subtype.val he)⟩

private theorem eq_on_compactLaplace {f g : C(compactRange X,ℝ)}
    (h : ∀ q,f (compactLaplace q)=g (compactLaplace q)) : f=g := by
  have hd : DenseRange (compactLaplace (X:=X)) :=
    ((denseRange_inclusion_iff (subset_closure (s:=range (laplace (X:=X))))).mpr subset_rfl).comp
      (rangeFactorization_surjective (f:=laplace (X:=X))).denseRange
      (continuous_inclusion subset_closure)
  have hAll := closure_minimal (show range compactLaplace⊆{p | f p=g p} from fun _ hp ↦ by
    rcases hp with ⟨q,rfl⟩
    exact h q) (isClosed_eq f.continuous g.continuous)
  rw [hd.closure_range] at hAll
  ext p
  exact hAll (mem_univ p)

private def coordinate (f : Test X) : C(compactRange X,ℝ) :=
  ⟨fun q ↦ (q.val f:ℝ),continuous_subtype_val.comp ((continuous_apply f).comp continuous_subtype_val)⟩

private def coordinateMonoid : Submonoid C(compactRange X,ℝ) where
  carrier := range coordinate
  one_mem' := ⟨0,eq_on_compactLaplace laplace_zero⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,eq_on_compactLaplace fun q ↦ laplace_add q f g⟩

private theorem coordinateAlgebra_separatesPoints :
    (Algebra.adjoin ℝ ((coordinateMonoid (X:=X)):Set C(compactRange X,ℝ))).SeparatesPoints := by
  intro x y h
  obtain ⟨f,hf⟩ : ∃ f,(x.val f:ℝ)≠(y.val f:ℝ) := by
    by_contra! hn
    exact h (Subtype.ext (funext fun f ↦ Subtype.ext (hn f)))
  exact ⟨coordinate f,⟨_,Algebra.subset_adjoin (mem_range_self f),rfl⟩,hf⟩

theorem tendsto_of_laplace [HasOuterApproxClosed X]
    {μ : ProbabilityMeasure (FiniteBorelObservation X)} {μs : ℕ→ProbabilityMeasure (FiniteBorelObservation X)}
    (hμ : (μ : Measure (FiniteBorelObservation X)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : Test X,Tendsto (fun n ↦ ∫ q,(laplace q f:ℝ) ∂μs n)
      atTop (𝓝 (∫ q,(laplace q f:ℝ) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_compactEmbedding_testMonoid isEmbedding_compactLaplace hμ coordinateMonoid
    coordinateAlgebra_separatesPoints
  rintro _ ⟨f,rfl⟩
  exact h f

theorem tendsto_probability_of_null_frontier [HasOuterApproxClosed X]
    {J : Type*} {l : Filter J} {μ : ProbabilityMeasure (FiniteBorelObservation X)}
    {μs : J→ProbabilityMeasure (FiniteBorelObservation X)}
    (hμ : (μ:Measure (FiniteBorelObservation X)).InnerRegularWRT IsCompact IsOpen)
    (h : Tendsto μs l (𝓝 μ)) {E : Set (FiniteBorelObservation X)}
    (hE : (μ:Measure (FiniteBorelObservation X)) (frontier E)=0) :
    Tendsto (fun n ↦ (μs n:Measure (FiniteBorelObservation X)) E) l
      (𝓝 ((μ:Measure (FiniteBorelObservation X)) E)) :=
  tendsto_measure_of_null_frontier
    (fun _ hU ↦ le_liminf_measure_open_of_compactEmbedding_weak isEmbedding_compactLaplace hμ h hU) hE

end FiniteBorelObservation

end NHBandPoisson
