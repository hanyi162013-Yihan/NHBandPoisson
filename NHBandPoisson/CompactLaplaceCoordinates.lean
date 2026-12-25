module

public import NHBandPoisson.CompactTestLawConvergence

/-! Multiplicative Laplace coordinates in the unit cube determine a
weak law when they embed the observation space. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace NHBandPoisson

variable {X T : Type*} [TopologicalSpace X]

private abbrev LaplaceCube (T : Type*) := T→Icc (0:ℝ) 1

private def compactLaplaceRange (L : X→LaplaceCube T) : Set (LaplaceCube T) := closure (range L)

private instance (L : X→LaplaceCube T) : CompactSpace (compactLaplaceRange L) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private def compactLaplace (L : X→LaplaceCube T) (q : X) : compactLaplaceRange L :=
  ⟨L q,subset_closure (mem_range_self q)⟩

private theorem isEmbedding_compactLaplace {L : X→LaplaceCube T} (h : IsEmbedding L) :
    IsEmbedding (compactLaplace L) :=
  ⟨(IsInducing.of_comp_iff (f:=compactLaplace L) IsInducing.subtypeVal).mp h.isInducing,
    fun _ _ he ↦ h.injective (congrArg Subtype.val he)⟩

private theorem eq_on_compactLaplace {L : X→LaplaceCube T} {f g : C(compactLaplaceRange L,ℝ)}
    (h : ∀ q,f (compactLaplace L q)=g (compactLaplace L q)) : f=g := by
  have hd : DenseRange (compactLaplace L) :=
    ((denseRange_inclusion_iff (subset_closure (s:=range L))).mpr subset_rfl).comp
      (rangeFactorization_surjective (f:=L)).denseRange (continuous_inclusion subset_closure)
  have hAll := closure_minimal (show range (compactLaplace L)⊆{p | f p=g p} from fun _ hp ↦ by
    rcases hp with ⟨q,rfl⟩
    exact h q) (isClosed_eq f.continuous g.continuous)
  rw [hd.closure_range] at hAll
  ext p
  exact hAll (mem_univ p)

private def laplaceCoordinate (L : X→LaplaceCube T) (t : T) : C(compactLaplaceRange L,ℝ) :=
  ⟨fun q ↦ (q.val t:ℝ),continuous_subtype_val.comp ((continuous_apply t).comp continuous_subtype_val)⟩

private def laplaceCoordinateMonoid [Zero T] [Add T] (L : X→LaplaceCube T)
    (hZero : ∀ x,(L x 0:ℝ)=1)
    (hAdd : ∀ x f g,(L x (f+g):ℝ)=(L x f:ℝ)*(L x g:ℝ)) : Submonoid C(compactLaplaceRange L,ℝ) where
  carrier := range (laplaceCoordinate L)
  one_mem' := ⟨0,eq_on_compactLaplace hZero⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,eq_on_compactLaplace (fun q ↦ hAdd q f g)⟩

private theorem laplaceCoordinateAlgebra_separatesPoints [Zero T] [Add T]
    (L : X→LaplaceCube T) (hZero : ∀ x,(L x 0:ℝ)=1)
    (hAdd : ∀ x f g,(L x (f+g):ℝ)=(L x f:ℝ)*(L x g:ℝ)) :
    (Algebra.adjoin ℝ ((laplaceCoordinateMonoid L hZero hAdd):Set C(compactLaplaceRange L,ℝ))).SeparatesPoints := by
  intro x y h
  obtain ⟨f,hf⟩ : ∃ f,(x.val f:ℝ)≠(y.val f:ℝ) := by
    by_contra! hn
    exact h (Subtype.ext (funext fun f ↦ Subtype.ext (hn f)))
  exact ⟨laplaceCoordinate L f,⟨_,Algebra.subset_adjoin (mem_range_self f),rfl⟩,hf⟩

theorem tendsto_of_laplaceCoordinates [MeasurableSpace X] [OpensMeasurableSpace X]
    [Zero T] [Add T] (L : X→T→Icc (0:ℝ) 1) (he : IsEmbedding L)
    (hZero : ∀ x,(L x 0:ℝ)=1) (hAdd : ∀ x f g,(L x (f+g):ℝ)=(L x f:ℝ)*(L x g:ℝ))
    {μ : ProbabilityMeasure X} {μs : ℕ→ProbabilityMeasure X}
    (hμ : (μ:Measure X).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : T,Tendsto (fun n ↦ ∫ q,(L q f:ℝ) ∂μs n) atTop (𝓝 (∫ q,(L q f:ℝ) ∂μ))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_compactEmbedding_testMonoid (isEmbedding_compactLaplace he) hμ
    (laplaceCoordinateMonoid L hZero hAdd) (laplaceCoordinateAlgebra_separatesPoints L hZero hAdd)
  rintro _ ⟨f,rfl⟩
  exact h f

end NHBandPoisson
