module

public import NHBandPoisson.CrossoverBulkHardAngularFullRadialSchur
public import NHBandPoisson.CrossoverBulkSchurReferenceTransport

/-! Physical-coordinate transport also preserves each radial sector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Y[" k "," l "]" => J[l]→G[k]
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem map_crossoverBulkHardCanonicalSchurSectorReference_smul
    {k l : ℕ} {δ q t : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (W : ℕ) (hW : 0<W) (ht : 0<t) (ε b : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance l q (W:ℝ)).PosDef)
    (ζ : G[k]→M[k]) (Z : Y[k,l]→V[k,l]) (S : Set (J[l]→M[k]))
    (h₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l W q univ≠⊤) :
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    let f (x : X[k,l]×((J[l]→M[k])×Y[k,l])) := (x.2.1,(x.2.2,e x.1))
    let P := crossoverBulkHardCanonicalSchurSectorReference k l W q t ε b ζ Z S
    let R := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
      S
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
