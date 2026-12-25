module

public import NHBandPoisson.CompactTestLawConvergence
public import NHBandPoisson.PlanarVagueSecondCountable

/-! Products of compact-test Laplace functionals determine the
joint weak limit of a finite tuple of planar configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

variable {I : Type*} [Fintype I]

private abbrev FamilyLaplaceCube (I : Type*) := I → PlanarLaplaceTest → Set.Icc (0:ℝ) 1

private def familyLaplaceCoordinates (p : I → PlanarVagueMeasure) : FamilyLaplaceCube I :=
  fun i ↦ laplace (p i)

private theorem isEmbedding_familyLaplaceCoordinates : IsEmbedding (familyLaplaceCoordinates (I:=I)) := by
  exact IsEmbedding.piMap fun _ ↦ ⟨isInducing_laplace,injective_laplace⟩

private def compactFamilyLaplaceRange (I : Type*) : Set (FamilyLaplaceCube I) :=
  closure (range familyLaplaceCoordinates)

private instance : CompactSpace (compactFamilyLaplaceRange I) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private def compactFamilyLaplace (p : I → PlanarVagueMeasure) : compactFamilyLaplaceRange I :=
  ⟨familyLaplaceCoordinates p,subset_closure (mem_range_self p)⟩

private theorem isEmbedding_compactFamilyLaplace : IsEmbedding (compactFamilyLaplace (I:=I)) := by
  refine ⟨(IsInducing.of_comp_iff (f:=compactFamilyLaplace) IsInducing.subtypeVal).mp
    isEmbedding_familyLaplaceCoordinates.isInducing,?_⟩
  exact fun _ _ h ↦ isEmbedding_familyLaplaceCoordinates.injective (congrArg Subtype.val h)

private theorem denseRange_compactFamilyLaplace : DenseRange (compactFamilyLaplace (I:=I)) := by
  exact ((denseRange_inclusion_iff (subset_closure (s:=range (familyLaplaceCoordinates (I:=I))))).mpr subset_rfl).comp
    (rangeFactorization_surjective (f:=familyLaplaceCoordinates)).denseRange (continuous_inclusion subset_closure)

private theorem continuousMap_eq_on_compactFamilyLaplace
    {f g : C(compactFamilyLaplaceRange I,ℝ)} (h : ∀ p,f (compactFamilyLaplace p)=g (compactFamilyLaplace p)) :
    f=g := by
  let S := {p : compactFamilyLaplaceRange I | f p=g p}
  have hS : IsClosed S := isClosed_eq f.continuous g.continuous
  have hAll := closure_minimal (show range compactFamilyLaplace⊆S from fun _ hp ↦ by
    rcases hp with ⟨p,rfl⟩
    exact h p) hS
  rw [denseRange_compactFamilyLaplace.closure_range] at hAll
  ext p
  exact hAll (mem_univ p)

private def jointLaplaceCoordinate (f : I → PlanarLaplaceTest) : C(compactFamilyLaplaceRange I,ℝ) :=
  ⟨fun p ↦ ∏ i,(p.val i (f i):ℝ),continuous_finsetProd _ fun i _ ↦
    continuous_subtype_val.comp ((continuous_apply (f i)).comp ((continuous_apply i).comp continuous_subtype_val))⟩

private theorem jointLaplaceCoordinate_zero : jointLaplaceCoordinate (0 : I → PlanarLaplaceTest)=1 := by
  apply continuousMap_eq_on_compactFamilyLaplace
  intro p
  change (∏ i,(laplace (p i) 0:ℝ))=1
  simp only [laplace_zero,Finset.prod_const_one]

private theorem jointLaplaceCoordinate_add (f g : I → PlanarLaplaceTest) :
    jointLaplaceCoordinate (f+g)=jointLaplaceCoordinate f*jointLaplaceCoordinate g := by
  apply continuousMap_eq_on_compactFamilyLaplace
  intro p
  change (∏ i,(laplace (p i) (f i+g i):ℝ)) =
    (∏ i,(laplace (p i) (f i):ℝ))*(∏ i,(laplace (p i) (g i):ℝ))
  simp_rw [laplace_add,Finset.prod_mul_distrib]

private def jointLaplaceMonoid : Submonoid C(compactFamilyLaplaceRange I,ℝ) where
  carrier := range jointLaplaceCoordinate
  one_mem' := ⟨(0 : I → PlanarLaplaceTest),jointLaplaceCoordinate_zero (I:=I)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,jointLaplaceCoordinate_add f g⟩

private theorem jointLaplaceCoordinate_single (i : I) (f : PlanarLaplaceTest) :
    ∃ g : I → PlanarLaplaceTest,∀ x : compactFamilyLaplaceRange I,
      jointLaplaceCoordinate g x = (x.val i f:ℝ) := by
  classical
  let g := Function.update (0 : I → PlanarLaplaceTest) i f
  let G : C(compactFamilyLaplaceRange I,ℝ) :=
    ⟨fun p ↦ (p.val i f:ℝ),continuous_subtype_val.comp
      ((continuous_apply f).comp ((continuous_apply i).comp continuous_subtype_val))⟩
  have hG : jointLaplaceCoordinate g=G := by
    apply continuousMap_eq_on_compactFamilyLaplace
    intro p
    change (∏ j,(laplace (p j) (g j):ℝ))=(laplace (p i) f:ℝ)
    rw [Finset.prod_eq_single i]
    · simp only [g,Function.update_self]
    · intro j _ hij
      simp only [g,Function.update_of_ne hij,Pi.zero_apply,laplace_zero]
    · simp
  refine ⟨g,fun x ↦ ?_⟩
  rw [hG]
  rfl

private theorem jointLaplaceAlgebra_separatesPoints :
    (Algebra.adjoin ℝ ((jointLaplaceMonoid (I:=I)):Set C(compactFamilyLaplaceRange I,ℝ))).SeparatesPoints := by
  intro x y h
  obtain ⟨i,f,hf⟩ : ∃ i f,(x.val i f:ℝ)≠(y.val i f:ℝ) := by
    by_contra! hn
    exact h (Subtype.ext (funext fun i ↦ funext fun f ↦ Subtype.ext (hn i f)))
  obtain ⟨g,hg⟩ := jointLaplaceCoordinate_single i f
  refine ⟨jointLaplaceCoordinate g,⟨_,Algebra.subset_adjoin (mem_range_self g),rfl⟩,?_⟩
  rw [hg x,hg y]
  exact hf

theorem tendsto_of_jointLaplace {μ : ProbabilityMeasure (I → PlanarVagueMeasure)}
    {μs : ℕ → ProbabilityMeasure (I → PlanarVagueMeasure)}
    (hμ : (μ : Measure (I → PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : I → PlanarLaplaceTest,
      Tendsto (fun n ↦ ∫ p : I → PlanarVagueMeasure,(∏ i,(laplace (p i) (f i):ℝ)) ∂μs n)
        atTop (𝓝 (∫ p : I → PlanarVagueMeasure,(∏ i,(laplace (p i) (f i):ℝ)) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_compactEmbedding_testMonoid isEmbedding_compactFamilyLaplace hμ
    jointLaplaceMonoid jointLaplaceAlgebra_separatesPoints
  rintro _ ⟨f,rfl⟩
  exact h f

end NHBandPoisson.PlanarVagueMeasure
