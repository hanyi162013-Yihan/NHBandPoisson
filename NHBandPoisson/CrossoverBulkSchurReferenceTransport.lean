module

public import NHBandPoisson.CrossoverBulkHardAngularSchurTail
public import NHBandPoisson.CrossoverBulkPositiveClippedDensity
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! Change the hard reference from physical positive increments to
the measured coordinates used by the retained bulk marks. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

theorem measurePreserving_crossoverSchurReferenceRotate
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (κ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite κ] (e : A ≃ᵐ D) :
    MeasurePreserving (fun x : A×(B×C) ↦ (x.2.1,(x.2.2,e x.1)))
      (μ.prod (ν.prod κ)) (ν.prod (κ.prod (μ.map e))) := by
  let f : ((B×C)×A) ≃ᵐ B×(C×A) := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving (Prod.swap : A×(B×C)→(B×C)×A) (μ.prod (ν.prod κ)) ((ν.prod κ).prod μ) :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving f ((ν.prod κ).prod μ) (ν.prod (κ.prod μ)) :=
    measurePreserving_prodAssoc ν κ μ
  have h₃ : MeasurePreserving (Prod.map id (Prod.map id e)) (ν.prod (κ.prod μ))
      (ν.prod (κ.prod (μ.map e))) := by
    have hm : Measurable (Prod.map id e : C×A→C×D) := measurable_id.prodMap e.measurable
    refine ⟨measurable_id.prodMap hm,?_⟩
    rw [← Measure.map_prod_map ν (κ.prod μ) measurable_id hm,Measure.map_id,
      ← Measure.map_prod_map κ μ measurable_id e.measurable,Measure.map_id]
  exact h₃.comp (h₂.comp h₁)

theorem restrict_ginibreFrameTrueTangentMeasure_eq_smul_normalized
    (k l W : ℕ) (q : ℝ) (D : Set (GinibreHermitianComponent (k+1)→RingIncrements (l+1)))
    (h₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l W q univ≠⊤) :
    (ginibreFrameTrueTangentMeasure k l W q).restrict D=
      ginibreFrameTrueTangentMeasure k l W q univ •
        (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict D := by
  unfold ginibreFrameNormalizedTrueTangentMeasure
  rw [Measure.restrict_smul,smul_smul,ENNReal.mul_inv_cancel h₀ h₁,one_smul]

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Y[" k "," l "]" => J[l]→G[k]
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem map_crossoverBulkHardCanonicalSchurReference_smul
    {k l : ℕ} {δ q t : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (W : ℕ) (hW : 0<W) (ht : 0<t) (ε d b : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance l q (W:ℝ)).PosDef)
    (ζ : G[k]→M[k]) (Z : Y[k,l]→V[k,l])
    (h₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l W q univ≠⊤) :
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    let f (x : X[k,l]×((J[l]→M[k])×Y[k,l])) := (x.2.1,(x.2.2,e x.1))
    let P := crossoverBulkHardCanonicalSchurReference k l W q t ε d b ζ Z
    let R := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
      (ginibreScalarWishartTube d)
    let U := (ginibreSpectralHeatBridge (k+1) t l).withDensity (crossoverBulkHardAngularLikelihood b t W q ζ Z)
    let κ := (ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε q (W:ℝ))
    ginibreFrameTrueTangentMeasure k l W q univ • P.map f=R.prod (U.prod κ) := by
  intro e f P R U κ
  let m := ginibreFrameTrueTangentMeasure k l W q univ
  let A := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))) :=
    inferInstance
  let : IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) t l) :=
    isProbabilityMeasure_ginibreSpectralHeatBridge _ ht _
  let : SFinite U := Measure.withDensity.instSFinite
  have hm : IsFiniteMeasure (ginibreFrameTrueTangentMeasure k l W q) := ⟨h₁.lt_top⟩
  have hA : IsFiniteMeasure A := by
    unfold A ginibreFrameNormalizedTrueTangentMeasure
    infer_instance
  have hMap : P.map f=R.prod (U.prod (A.map e)) :=
    (measurePreserving_crossoverSchurReferenceRotate A R U e).map_eq
  have hκ : κ=(m • A).map e := by
    rw [← restrict_ginibreFrameTrueTangentMeasure_eq_smul_normalized k l W q _ h₀ h₁]
    exact (map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ hq hBulk W hW ε hK).symm
  have he : Measurable (e : X[k,l]→(Fin l→HermitianMatrixCoordinates (k+1))) := e.measurable
  rw [hMap,hκ,Measure.map_smul _ he.aemeasurable,Measure.prod_smul_right,Measure.prod_smul_right]

end NHBandPoisson
