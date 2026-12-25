module

public import NHBandPoisson.CrossoverBulkPureFlavorTrace
public import NHBandPoisson.CrossoverBulkPositivePolarization
public import NHBandPoisson.CrossoverBulkPhysicalMixedKernel

/-! The pure positive contribution to the physical trace-log uses
the single-site quadratic and the paired linear stencils. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverBulkPhysicalPositiveTrace (a : ℂ) (x : J→X) : ℂ :=
  let Z (_ : J) : Block := ⟨0,0,0,0,0,0⟩
  let B (i : J) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
  let T := ginibreRingScalarDeterminantTerms a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Z B
  let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
  crossoverEdgeTraceLogCoefficient C (∑ c,(T c).embed (T c).leftLinearTensor)
    (∑ c,(T c).embed ((T c).leftQuadraticTensor (crossoverBulkPhysicalTensorLeftQuadratic x c)))

def crossoverBulkPositiveTraceWeight (a : ℂ) (c : Fin 9) : ℂ :=
  crossoverBulkTermScalar a c*crossoverBulkFlatRightScalar a c

def crossoverBulkPositiveTraceSingleReadout (a : ℂ) (x : J→X) (c : Fin 9) : ℂ :=
  ((k:ℂ)+1)*crossoverBulkPositiveTraceWeight a c*
    ∑ i, (crossoverBulkPhysicalPositiveQuadraticStencil c
      (crossoverBulkPositiveNeighborField x i) (crossoverBulkPositiveNeighborField x i)).trace

def crossoverBulkPositiveTracePairReadout (a : ℂ) (x : J→X) (c d : Fin 9) (j : J) : ℂ :=
  ((k:ℂ)+1)*crossoverBulkPositiveTraceWeight a c*crossoverBulkPositiveTraceWeight a d*
    ∑ i, (crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField x i)*
      crossoverBulkPhysicalPositiveLinearStencil d (crossoverBulkPositiveNeighborField x (i+j))).trace

set_option maxHeartbeats 4200000 in
theorem crossoverBulkPhysicalPositiveTensorTrace_eq_traceLag (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R R₁ V V₁ : J→M) (A : J→Block) (x : J→X) :
    let L (i : J) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A L
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    crossoverEdgeTraceLogCoefficient G (∑ c,(T c).embed (T c).leftLinearTensor)
      (∑ c,(T c).embed ((T c).leftQuadraticTensor (crossoverBulkPhysicalTensorLeftQuadratic x c)))=
      (∑ c,crossoverRankOneRegularSingleTraceCoefficient l a c*crossoverBulkPositiveTraceSingleReadout a x c)-
        (∑ c,∑ d,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a c d j*
          crossoverBulkPositiveTracePairReadout a x c d j)/2 := by
  intro L T G
  let D := crossoverBulkPhysicalTensorLeftQuadratic x
  let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  have hFlat (c : Fin 9) : (T c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
    (T c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
    (T c).scalar=crossoverBulkTermScalar a c :=
    ginibreRingScalarDeterminantTerms_flat_scalars a R R₁ V V₁ A L c
  have hSingle (c : Fin 9) : G₀⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset)
        (ginibreSiteEdgeLabel (T c).rowSite 0)=crossoverRankOneRegularSingleTraceCoefficient l a c := by
    fin_cases c <;> rfl
  have hPair (c d : Fin 9) (j : J) :
      ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite
        (T c).offset (T d).offset j=crossoverRankOneRegularTraceLagCoefficient l a c d j :=
    ginibreFlatQuadraticLagCoefficient_eq_rankOneTemplate a R R₁ V V₁ A L c d j
  have hQ (c : Fin 9) :
      ((k:ℂ)+1)*((T c).scalar*crossoverBulkFlatRightScalar a c)*(∑ i,(D c i).trace)=
        crossoverBulkPositiveTraceSingleReadout a x c := by
    rw [(hFlat c).2.2]
    simp only [D,crossoverBulkPhysicalTensorLeftQuadratic_eq_positive_stencil,
      crossoverBulkPositiveTraceSingleReadout,crossoverBulkPositiveTraceWeight]
  have hMat (c : Fin 9) (i : J) : (T c).linearLeft i=
      crossoverBulkPhysicalPositiveLinearStencil c (crossoverBulkPositiveNeighborField x i) :=
    ginibreRingScalarDeterminantTerms_linearLeft_positive_stencil a R R₁ V V₁ A x c i
  have hP (c d : Fin 9) (j : J) :
      ((k:ℂ)+1)*((T c).scalar*crossoverBulkFlatRightScalar a c)*((T d).scalar*crossoverBulkFlatRightScalar a d)*
        (∑ i,((T c).linearLeft i*(T d).linearLeft (i+j)).trace) =
      crossoverBulkPositiveTracePairReadout a x c d j := by
    simp only [(hFlat c).2.2,(hFlat d).2.2,hMat,crossoverBulkPositiveTracePairReadout,
      crossoverBulkPositiveTraceWeight]
  have h := crossoverEdgeTraceLogCoefficient_leftTensorTerms a hA T D (crossoverBulkFlatRightScalar a)
    (fun c ↦ (hFlat c).2.1)
  change crossoverEdgeTraceLogCoefficient G (∑ c,(T c).embed (T c).leftLinearTensor)
    (∑ c,(T c).embed ((T c).leftQuadraticTensor (D c))) =
    (∑ c,G₀⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset) (ginibreSiteEdgeLabel (T c).rowSite 0)*
      ((Fintype.card F:ℂ)*((T c).scalar*crossoverBulkFlatRightScalar a c)*(∑ i,(D c i).trace)))-
    (∑ c,∑ d,∑ j : J,ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite
      (T d).rowSite (T d).colSite (T c).offset (T d).offset j*
      ((Fintype.card F:ℂ)*((T c).scalar*crossoverBulkFlatRightScalar a c)*
        ((T d).scalar*crossoverBulkFlatRightScalar a d)*
        (∑ i,((T c).linearLeft i*(T d).linearLeft (i+j)).trace)))/2 at h
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,hSingle,hPair,hQ,hP] using h

theorem crossoverBulkPhysicalPositiveTrace_eq_traceLag (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (x : J→X) :
    crossoverBulkPhysicalPositiveTrace a x=
      (∑ c,crossoverRankOneRegularSingleTraceCoefficient l a c*crossoverBulkPositiveTraceSingleReadout a x c)-
        (∑ c,∑ d,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a c d j*
          crossoverBulkPositiveTracePairReadout a x c d j)/2 :=
  crossoverBulkPhysicalPositiveTensorTrace_eq_traceLag a hA (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ ⟨0,0,0,0,0,0⟩) x

end NHBandPoisson
