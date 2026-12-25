module

public import NHBandPoisson.CrossoverCenterPhysicalAmbientResponse
public import NHBandPoisson.CrossoverSpatialRegularResidual

/-! On a bounded physical chart the finite residual and its ordered
causal model differ only on exceptional cuts with small entries. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Kronecker Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "HS" => ginibreComplexFrobeniusSq

set_option maxHeartbeats 4300000 in
theorem ginibreComplexFrobeniusSq_crossoverCenterPhysicalCausal_error_le
    (x : X[l]) (hl : 3≤l+1) (y : J[l]→U) (D B : M)
    {W K : ℝ} (hW : 0<W) (hK : 0≤K) (hD : ‖D‖≤K) (hB : ‖B‖≤K) :
    let h := ginibreFramePhysicalPrefix x
    let Q₀ := ginibreRingAmplitudeFrameFromHeights h
    let Q := ginibreRingFrameNormalScale l • Q₀
    let A (i : J[l]) := crossoverPhysicalCausalTopFrame (h i)
    let G (i : J[l]) := ginibreFrameSiteMass h i
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let Y := ginibreRingResidualBySite Q ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer Q
    let Z := ginibreRingCausalAmplitudeResidual Q ((σ:ℂ) • B) D σ
    let E := ((k+1:ℝ)^4*K^2*(K+K^3))+K^2*‖crossoverTensorSource D B‖
    (∀ i,‖G i‖≤K) →
    (∀ i,IsUnit (∑ j,ginibreRingOrdinaryWeight i j • G j : M).det) →
    (∀ i,‖(∑ j,ginibreRingOrdinaryWeight i j • G j : M)⁻¹‖≤K) →
    (∀ i,‖A i‖≤K ∧ ‖(A i)⁻¹‖≤K) →
    HS (crossoverPhysicalGaugedResidual y Y-crossoverPhysicalGaugedResidual y Z)≤
      2*((Fintype.card P:ℝ)^2*(4*E^2/W)) := by
  intro h Q₀ Q A G σ Y Z E hG hS hSi hA
  have hσ : 0≤σ := by unfold σ; positivity
  have hG' (i : J[l]) : (ginibreRingBlockRows Q₀ i)ᴴ*ginibreRingBlockRows Q₀ i=G i := by
    simp [Q₀,G,ginibreFrameSiteMass]
  have hA' (i : J[l]) : ginibreRingBlockRows Q₀ i ⊗ₖ (1:M)=A i := rfl
  have hAu (i : J[l]) : IsUnit (A i).det := by
    have h := (ginibreFramePhysicalPrefix_isUnit_det x i).star
    rw [← Matrix.det_conjTranspose] at h
    exact (ginibreKronecker_one_det_inv (ginibreFramePhysicalPrefix x i)ᴴ h).1
  have hY : Y=crossoverArcLiftedSourceResidual G D B 0 A (fun i ↦ (A i)⁻¹) σ := by
    dsimp only [Y,Q]
    rw [← ginibreRingSpatialResidualBySite_zero,
      ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame Q₀ B D 0 σ
        (ginibreRingFrameNormalScale_ne_zero l) (by simpa only [hG'] using hS)
        (by simpa only [hA'] using hAu),
      ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
    simp only [hG',hA']
  refine ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_causal_error_le
    x hl ((σ:ℂ) • B) D σ y (C:=E) hW ?_
  intro i j
  change ‖Y i j-Z i j‖≤E/Real.sqrt ((l+1:ℝ)*W)
  have hYE : ‖Y i j‖≤σ*((k+1:ℝ)^4*K^2*(K+K^3)) := by
    rw [hY]
    exact norm_crossoverArcLiftedSourceResidual_entry_le G D B 0 A (fun i ↦ (A i)⁻¹) hσ hK
      (by simpa using fun _ : J[l] ↦ hD) (by simpa using fun _ : J[l] ↦ hB)
      hG hSi (fun j ↦ (hA j).1) (fun j ↦ (hA j).2) i.1 j.1 i.2 j.2
  have hZE : ‖Z i j‖≤σ*(K^2*‖crossoverTensorSource D B‖) := by
    have hZ : ginibreRingCausalSpatialBlock Z i.1 j.1=
        if j.1 < i.1 then (σ:ℂ) • (A i.1*crossoverTensorSource D B*(A j.1)⁻¹) else 0 :=
      crossoverPhysicalCausal_spatial_blocks x D B σ i.1 j.1
    change ‖ginibreRingCausalSpatialBlock Z i.1 j.1 i.2 j.2‖≤_
    rw [hZ]
    split_ifs
    · rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ]
      apply mul_le_mul_of_nonneg_left _ hσ
      refine (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ?_
      calc
        _ ≤ ‖A i.1‖*‖crossoverTensorSource D B‖*‖(A j.1)⁻¹‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ K*‖crossoverTensorSource D B‖*K := by gcongr <;> first | exact (hA i.1).1 | exact (hA j.1).2
        _ = _ := by ring
    · simp only [Matrix.zero_apply,norm_zero]; positivity
  exact (norm_sub_le _ _).trans ((add_le_add hYE hZE).trans_eq (by unfold E σ; ring))

end NHBandPoisson
