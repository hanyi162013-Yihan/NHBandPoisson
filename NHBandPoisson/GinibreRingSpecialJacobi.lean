module

public import NHBandPoisson.GinibreRingAugmentedGauge
public import NHBandPoisson.GinibreCycleSpecialJacobi
public import NHBandPoisson.GinibreCycleNormalStability
public import NHBandPoisson.GinibreJacobiRawNormal

/-! The actual ring scalar operator in cyclic mode coordinates has the
Jacobi factorization with the normalized site and edge normals. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def ginibreCycleModeToRingIndex (l : ℕ) (X : Type*) :
    ((X×Fin l)⊕X) ≃ (Fin (l+1)×X) :=
  (ginibreCycleModeEquiv l X).trans (Equiv.prodComm X (Fin (l+1)))

theorem ginibreScalarAugmentedOperator_submatrix {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (B Θ K : Matrix I I ℂ) (a : ℂ) (e : X ≃ I) :
    (ginibreScalarAugmentedOperator B Θ K a).submatrix (Equiv.sumCongr e e) (Equiv.sumCongr e e)=
      ginibreScalarAugmentedOperator (B.submatrix e e) (Θ.submatrix e e) (K.submatrix e e) a := by
  ext (i|i) (j|j) <;> rfl

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "X" => F×F
local notation "I" => J×X
local notation "A" => (X×Fin l)⊕X
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 4700000 in
theorem exists_ginibreRingScalarSpecialJacobi (g h R : J → M) (Y : J → U) (a : ℂ)
    (H : J → Matrix X X ℂ) (hH : ∀ s, IsUnit (H s).det)
    (hF : (∑ s, H s*(H s)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix X X ℂ))
    (hT : IsUnit (ginibreRingUngaugedAugmented g h R Y a).det) :
    let e := ginibreCycleModeToRingIndex l X
    let ee := Equiv.sumCongr e e
    let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let P := ginibreCycleFrameAdjoint l H
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let D := P*ginibreFlavoredCycleDifference l*P⁻¹
    ∃ Q Z : Matrix A (X×Fin l) ℂ, ∃ V : Matrix X X ℂ,
      Matrix.fromCols Q (P*v)∈Matrix.unitaryGroup A ℂ ∧
      Matrix.fromCols Z (P⁻¹ᴴ*v*V)∈Matrix.unitaryGroup A ℂ ∧
      let C := Matrix.fromBlocks (P*v) 0 0 (P⁻¹ᴴ*v*V)
      let G := (((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, (H s*(H s)ᴴ)⁻¹
      (ginibreSpecialSiteCompressed B Θ K D a Q).det=
        (((l+1:ℕ):ℂ)^(2*Fintype.card X)*G.det) *
          ((ginibreRingGaugedAugmented g h R Y a).det*(Cᴴ*T⁻¹*C).det) := by
  intro e ee T B Θ K P v D
  have ht : T=ginibreScalarAugmentedOperator B Θ K a := by
    unfold T B Θ K ginibreRingUngaugedAugmented
    exact ginibreScalarAugmentedOperator_submatrix _ _ _ a e
  have hDetT : T.det=(ginibreRingUngaugedAugmented g h R Y a).det :=
    Matrix.det_submatrix_equiv_self ee _
  have hT' : IsUnit (ginibreScalarAugmentedOperator B Θ K a).det := by rwa [← ht,hDetT]
  obtain ⟨Q,Z,V,hQ,hZ,hEq⟩ := exists_ginibreCycleSpecialJacobi l H hH hF B Θ K a hT'
  refine ⟨Q,Z,V,hQ,hZ,?_⟩
  intro C G
  change (ginibreSpecialSiteCompressed B Θ K D a Q).det =
    (((l+1:ℕ):ℂ)^(2*Fintype.card X)*G.det)*
      ((ginibreRingGaugedAugmented g h R Y a).det*(Cᴴ*T⁻¹*C).det)
  rw [det_ginibreRingGaugedAugmented_eq_ungauged,← hDetT,ht]
  exact hEq

end NHBandPoisson
