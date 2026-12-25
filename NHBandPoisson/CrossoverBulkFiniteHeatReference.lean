module

public import NHBandPoisson.CrossoverBulkSchurReferenceTransport
public import NHBandPoisson.CrossoverBulkFiniteHeatCoarea

/-! The finite Haar formula uses the true positive-frame measure. The
readout arranges the full Wishart and heat factors in the order used by
the canonical continuum limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

theorem measurePreserving_crossoverBulkHeatProductReadout
    {X R G Y C : Type*} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace G]
    [MeasurableSpace Y] [MeasurableSpace C]
    (α : Measure X) (μ : Measure R) (H : Measure G) (ν : Measure Y)
    [SFinite α] [SFinite μ] [SFinite H] [SFinite ν] (e : X≃ᵐ C) :
    MeasurePreserving (fun x : (X×R)×(G×Y) ↦ (x.2.1,(x.1.2,(x.2.2,e x.1.1))))
      ((α.prod μ).prod (H.prod ν)) (H.prod (μ.prod (ν.prod (α.map e)))) := by
  have h₁ := (measurePreserving_prodAssoc (α.prod μ) H ν).symm MeasurableEquiv.prodAssoc
  have h₂ := (Measure.measurePreserving_swap (μ:=α.prod μ) (ν:=H)).prod (MeasurePreserving.id ν)
  have h₃ := measurePreserving_prodAssoc H (α.prod μ) ν
  have h₄ := (MeasurePreserving.id H).prod (measurePreserving_prodAssoc α μ ν)
  have h₅ := (MeasurePreserving.id H).prod (measurePreserving_crossoverSchurReferenceRotate α μ ν e)
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "Y" => J→G
local notation "R" => J→M
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)

def crossoverBulkHeatProductReadout (x : (X×R)×(G×Y)) : G×(R×(Y×C)) :=
  (x.2.1,(x.1.2,(x.2.2,ginibreFrameQuadraticReadoutEquiv (k+1) l x.1.1)))

def crossoverBulkHeatGramSector (r : ℝ) : Set (G×(R×(Y×C))) :=
  {x | (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm x.2.2.2∈ginibreTangentGramIncrementChart k l r}

theorem measurableSet_crossoverBulkHeatGramSector (r : ℝ) :
    MeasurableSet (crossoverBulkHeatGramSector (k:=k) (l:=l) r) :=
  (((ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable).comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (measurableSet_ginibreTangentGramIncrementChart k l r)

theorem map_crossoverBulkFullWishartHeatGramReference
    {δ q : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (W : ℕ) (hW : 0<W) (ε r : ℝ) (ν : Measure Y) [SFinite ν]
    (hK : (ginibreCyclicComplexRowCovariance l q (W:ℝ)).PosDef)
    (h₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l W q univ≠⊤)
    (hIn : ginibreTangentGramIncrementChart k l r⊆ginibreFrameClippingBox ε) :
    let P := ginibreFrameTrueTangentMeasure k l W q
    let α := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreTangentGramIncrementChart k l r)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let H := complexUnitaryHaar F
    let η := (ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε q (W:ℝ))
    P univ • (((α.prod μ).prod (H.prod ν)).map crossoverBulkHeatProductReadout) =
      (H.prod (μ.prod (ν.prod η))).restrict (crossoverBulkHeatGramSector r) := by
  intro P α μ H η
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
  let A := ginibreTangentGramIncrementChart k l r
  let B := ginibreFrameClippingBox (k:=k) (n:=l) ε
  let : IsFiniteMeasure P := ⟨h₁.lt_top⟩
  let : IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W q) :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure h₀ h₁
  let : IsFiniteMeasure α := by unfold α; infer_instance
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hMap : (((α.prod μ).prod (H.prod ν)).map crossoverBulkHeatProductReadout)=
      H.prod (μ.prod (ν.prod (α.map e))) :=
    (measurePreserving_crossoverBulkHeatProductReadout α μ H ν e).map_eq
  have hA : MeasurableSet A := measurableSet_ginibreTangentGramIncrementChart k l r
  have hAe : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
  let : IsProbabilityMeasure (ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)) :=
    isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ _ _
  let : SFinite η := Measure.withDensity.instSFinite
  have hPre : e ⁻¹' (e.symm ⁻¹' A)=A := by ext x; simp
  have hη : η.restrict (e.symm ⁻¹' A)=(P.restrict A).map e := by
    have hη₀ : (P.restrict B).map e=η :=
      map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ hq hBulk W hW ε hK
    rw [← hη₀]
    change ((P.restrict B).map e).restrict (e.symm ⁻¹' A)=_
    rw [Measure.restrict_map e.measurable hAe,hPre,Measure.restrict_restrict_of_subset hIn]
  have hSector : crossoverBulkHeatGramSector (k:=k) (l:=l) r =
      (univ : Set G) ×ˢ ((univ : Set R) ×ˢ ((univ : Set Y) ×ˢ (e.symm ⁻¹' A))) := by
    ext x
    simp [crossoverBulkHeatGramSector,A,e]
  rw [hMap,hSector,← Measure.prod_restrict,← Measure.prod_restrict,← Measure.prod_restrict]
  simp only [Measure.restrict_univ,hη]
  rw [restrict_ginibreFrameTrueTangentMeasure_eq_smul_normalized k l W q A h₀ h₁,
    Measure.map_smul _ e.measurable.aemeasurable,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.prod_smul_right]

theorem crossoverBulkHeatGramSector_compl_mass_le
    (μ : Measure R) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν]
    (P₀ : Measure X) [SFinite P₀] (B : Set X) (r : ℝ) :
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    let η := (P₀.restrict B).map e
    let H := complexUnitaryHaar F
    (H.prod (μ.prod (ν.prod η))) (crossoverBulkHeatGramSector (k:=k) (l:=l) r)ᶜ ≤
      ν univ * P₀ (ginibreTangentGramIncrementChart k l r)ᶜ := by
  intro e η H
  let A := ginibreTangentGramIncrementChart k l r
  have hA : MeasurableSet A := measurableSet_ginibreTangentGramIncrementChart k l r
  have hS : (crossoverBulkHeatGramSector (k:=k) (l:=l) r)ᶜ =
      (univ : Set G) ×ˢ ((univ : Set R) ×ˢ ((univ : Set Y) ×ˢ (e.symm ⁻¹' Aᶜ))) := by
    ext x
    simp [crossoverBulkHeatGramSector,A,e]
  rw [hS,Measure.prod_prod,measure_univ,one_mul,Measure.prod_prod,measure_univ,one_mul,Measure.prod_prod]
  apply mul_le_mul' le_rfl
  rw [show η (e.symm ⁻¹' Aᶜ)=(P₀.restrict B) Aᶜ from by
    unfold η
    rw [Measure.map_apply e.measurable (e.symm.measurable hA.compl)]
    congr 1
    ext x
    simp]
  exact Measure.restrict_le_self Aᶜ

end NHBandPoisson
