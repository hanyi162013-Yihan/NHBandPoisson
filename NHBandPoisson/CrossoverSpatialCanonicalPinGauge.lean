module

public import NHBandPoisson.CrossoverPhysicalSpatialGauge
public import NHBandPoisson.GinibreFlavorBasis
public import NHBandPoisson.GinibreRingAmplitudeGauge
public import NHBandPoisson.GinibreCanonicalSchurFrame

/-! Equal site Grams give identical spatial pin factors, including the
Gaussian cost and the special determinant in polar coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix I F ℂ
local notation "N" => Matrix I (Fin ((k+1)*l)) ℂ
local notation "P" => Fin ((k+1)*l)

set_option maxHeartbeats 5600000 in
theorem ginibreRingSpatialSpecialRadialFactor_changeComplement
    (z : F → ℂ) (B : J → M) (a : J → ℂ) (ε : ℝ) (Q : A) (U V : N)
    (hU : U*Uᴴ+Q*Qᴴ=1) (hV : V*Vᴴ+Q*Qᴴ=1)
    (R : J → M) (Y : J → ComplexUnitary F) :
    ginibreRingSpatialSpecialRadialFactor z B a ε Q V R Y =
      ginibreRingSpatialSpecialRadialFactor z B a ε Q U R Y := by
  let e := ginibreRingFramePivotLayout l (k+1)
  have hGram (W : N) (hW : W*Wᴴ+Q*Qᴴ=1) : (Matrix.fromCols Q W)ᴴ*(Matrix.fromCols Q W)=1 := by
    apply (Matrix.mul_eq_one_comm_of_equiv e).mp
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
    exact (add_comm _ _).trans hW
  obtain ⟨T,hT⟩ := exists_unitary_change_schurFlagComplement e Q U V (hGram U hU) (hGram V hV)
  let Z := Matrix.diagonal (fun i : I => -(ε : ℂ)*a i.1)
  let D (W : N) := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q W W B Z
  let E (W : N) (i : J) := Wᴴ*ginibreRingAmplitudeBlock i*W
  let C (W : N) (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q W
  have hD : D V = T.valᴴ*D U*T.val := by
    simp only [← hT,D,ginibreSpatialProjectedFlagMean,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hE (i : J) : E V i = T.valᴴ*E U i*T.val := by
    simp only [← hT,E,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hC (i : J) : C V i = T.valᴴ*C U i*T.val := by
    simp only [← hT,C,flagComplementCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (ginibreFormalSpecialMatrix (RingHom.id ℂ) (D V) z (E V) (C V)
    (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det =
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) (D U) z (E U) (C U)
      (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det
  rw [hD, funext hE, funext hC]
  exact det_ginibreFormalSpecialMatrix_changeBasis T (D U) z (E U) (C U) _ _

set_option maxHeartbeats 6400000 in
theorem ginibreSpatialPinFactors_eq_of_site_grams
    (Q V : A) (U T : N) (hU : U*Uᴴ+Q*Qᴴ=1) (hT : T*Tᴴ+V*Vᴴ=1)
    (hInv : ∀ i, IsUnit (ginibreRingBlockRows Q i).det)
    (hGram : ∀ i, (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i =
      (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i)
    (z : F → ℂ) (B : J → M) (a : J → ℂ) (ε : ℝ) (R : J → M) (Y : J → ComplexUnitary F) :
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q B =
        ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V B ∧
      ginibreRingSpatialSpecialRadialFactor z B a ε Q U R Y =
        ginibreRingSpatialSpecialRadialFactor z B a ε V T R Y := by
  obtain ⟨G,hG,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hInv hGram
  have hCost := ginibreSpatialMeanCost_amplitude_gauge G hE hΛ Q B
  rw [hG] at hCost
  refine ⟨hCost.symm,?_⟩
  let U₁ := G.val*U
  have hU₁ : U₁*U₁ᴴ+V*Vᴴ=1 := by
    calc
      _ = G.val*(U*Uᴴ+Q*Qᴴ)*G.valᴴ := by
        rw [← hG]
        simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by
        rw [hU, Matrix.mul_one]
        exact Unitary.mul_star_self_of_mem G.property
  have hDet := ginibreRingSpatialSpecialRadialFactor_amplitude_gauge G hE hΛ z B a ε Q U R Y
  rw [hG] at hDet
  exact hDet.symm.trans
    (ginibreRingSpatialSpecialRadialFactor_changeComplement z B a ε V T U₁ hT hU₁ R Y)

end NHBandPoisson
