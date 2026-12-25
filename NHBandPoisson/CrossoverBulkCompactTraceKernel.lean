module

public import NHBandPoisson.CrossoverBulkCompactTraceConvolution
public import NHBandPoisson.CrossoverBulkPhysicalMixedKernel
public import NHBandPoisson.CrossoverBulkPureFlavorTrace

/-! The complete pure angular trace-log is a weighted sum of empirical
matrix lag traces. The kernel includes the radial correction. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Fin.IntCast Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverBulkCompactTraceOffset (s : Fin 3) : J := Int.cast (crossoverBulkTraceStencilOffset s)

def crossoverBulkCompactTraceLinearWeight (a : ℂ) (c : Fin 9) (s : Fin 3) : ℂ :=
  (-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) c s:ℂ)

def crossoverBulkCompactTraceSingleWeight (a : ℂ) (c : Fin 9) : ℂ :=
  crossoverRankOneRegularSingleTraceCoefficient l a c*crossoverBulkTermScalar a c*
    crossoverBulkFlatLeftScalar c

def crossoverBulkCompactTracePairWeight (a : ℂ) (c d : Fin 9) (j : J) : ℂ :=
  crossoverRankOneRegularTraceLagCoefficient l a c d j*
    (crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)*
    (crossoverBulkTermScalar a d*crossoverBulkFlatLeftScalar d)

def crossoverBulkCompactTraceSingleReadout (a : ℂ) (Y : J→M) (c : Fin 9) : ℂ :=
  ((k:ℂ)+1)*(crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)*
    (crossoverBulkCompactLocalCoefficient (‖a‖^2) c*crossoverBulkCompactTraceLag Y 0-
      (if c=0 then 2*((‖a‖^2:ℝ):ℂ)/9 else 0)*crossoverBulkCompactTraceLag Y 1)

def crossoverBulkCompactTracePairReadout (a : ℂ) (Y : J→M) (c d : Fin 9) (j : J) : ℂ :=
  ((k:ℂ)+1)*(crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)*
    (crossoverBulkTermScalar a d*crossoverBulkFlatLeftScalar d)*
    ∑ u : Fin 3,∑ v : Fin 3,(crossoverBulkCompactTraceLinearWeight a c u*
      crossoverBulkCompactTraceLinearWeight a d v)*
      crossoverBulkCompactTraceLag Y (j+(crossoverBulkCompactTraceOffset v-crossoverBulkCompactTraceOffset u))

def crossoverBulkPhysicalCompactTrace (a : ℂ) (R V Y : J→M) (A B : J→Block) : ℂ :=
  let T := ginibreRingScalarDeterminantTerms a R
    (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i)
    V (fun i ↦ (-Complex.I) • Y i) A B
  let C := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
  crossoverEdgeTraceLogCoefficient C (∑ c,(T c).embed (T c).rightLinearTensor)
    (∑ c,(T c).embed ((T c).rightQuadraticTensor (crossoverBulkCompactQuadraticStencil (‖a‖^2) Y c)))

set_option maxHeartbeats 4200000 in
theorem crossoverBulkPhysicalCompactTrace_eq_traceLag (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R V Y : J→M) (A B : J→Block) (hY : ∀ i,(Y i).IsHermitian) :
    crossoverBulkPhysicalCompactTrace a R V Y A B =
      (∑ c,crossoverRankOneRegularSingleTraceCoefficient l a c*crossoverBulkCompactTraceSingleReadout a Y c)-
        (∑ c,∑ d,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a c d j*
          crossoverBulkCompactTracePairReadout a Y c d j)/2 := by
  let R₁ (i : J) := ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i
  let V₁ (i : J) := (-Complex.I) • Y i
  let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
  let D := crossoverBulkCompactQuadraticStencil (‖a‖^2) Y
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  have hFlat (c : Fin 9) : (T c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
    (T c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
    (T c).scalar=crossoverBulkTermScalar a c :=
    ginibreRingScalarDeterminantTerms_flat_scalars a R R₁ V V₁ A B c
  have hSingle (c : Fin 9) : G⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset)
        (ginibreSiteEdgeLabel (T c).rowSite 0)=crossoverRankOneRegularSingleTraceCoefficient l a c := by
    fin_cases c <;> rfl
  have hPair (c d : Fin 9) (j : J) :
      ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite (T d).rowSite (T d).colSite
        (T c).offset (T d).offset j=crossoverRankOneRegularTraceLagCoefficient l a c d j :=
    ginibreFlatQuadraticLagCoefficient_eq_rankOneTemplate a R R₁ V V₁ A B c d j
  have hQ (c : Fin 9) :
      ((k:ℂ)+1)*((T c).scalar*crossoverBulkFlatLeftScalar c)*(∑ i,(D c i).trace)=
        crossoverBulkCompactTraceSingleReadout a Y c := by
    rw [(hFlat c).2.2]
    exact congrArg (fun z : ℂ ↦ ((k:ℂ)+1)*(crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)*z)
      (sum_trace_crossoverBulkCompactQuadraticStencil _ Y hY c)
  have hMat (c : Fin 9) (i : J) : (T c).linearRight i=
      ∑ s,crossoverBulkCompactTraceLinearWeight a c s • Y (i+crossoverBulkCompactTraceOffset s) :=
    ginibreRingScalarDeterminantTerms_linearRight_compact_eq a R V Y A B hY c i
  have hP (c d : Fin 9) (j : J) :
      ((k:ℂ)+1)*((T c).scalar*crossoverBulkFlatLeftScalar c)*((T d).scalar*crossoverBulkFlatLeftScalar d)*
        (∑ i,((T c).linearRight i*(T d).linearRight (i+j)).trace) =
      crossoverBulkCompactTracePairReadout a Y c d j := by
    rw [(hFlat c).2.2,(hFlat d).2.2]
    simp only [hMat]
    exact congrArg (fun z : ℂ ↦ ((k:ℂ)+1)*(crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)*
      (crossoverBulkTermScalar a d*crossoverBulkFlatLeftScalar d)*z)
      (crossoverBulkCompactTraceLag_stencilPair_readout (crossoverBulkCompactTraceLinearWeight a c)
        (crossoverBulkCompactTraceLinearWeight a d) crossoverBulkCompactTraceOffset crossoverBulkCompactTraceOffset Y j)
  have h := crossoverEdgeTraceLogCoefficient_rightTensorTerms a hA T D crossoverBulkFlatLeftScalar
    (fun c ↦ (hFlat c).1)
  change crossoverBulkPhysicalCompactTrace a R V Y A B =
    (∑ c,G⁻¹ (ginibreSiteEdgeLabel (T c).colSite (T c).offset) (ginibreSiteEdgeLabel (T c).rowSite 0)*
      ((Fintype.card F:ℂ)*((T c).scalar*crossoverBulkFlatLeftScalar c)*(∑ i,(D c i).trace)))-
    (∑ c,∑ d,∑ j : J,ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite
      (T d).rowSite (T d).colSite (T c).offset (T d).offset j*
      ((Fintype.card F:ℂ)*((T c).scalar*crossoverBulkFlatLeftScalar c)*((T d).scalar*crossoverBulkFlatLeftScalar d)*
        (∑ i,((T c).linearRight i*(T d).linearRight (i+j)).trace)))/2 at h
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,hSingle,hPair,hQ,hP] using h

end NHBandPoisson
