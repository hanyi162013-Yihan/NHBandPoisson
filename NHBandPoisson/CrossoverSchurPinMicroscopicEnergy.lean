module

public import NHBandPoisson.CrossoverCanonicalMarkedGlobalAverage
public import NHBandPoisson.GinibreRadialShiftL2

/-! Explicit control of the marked diagonal energy and the true
radial translation by the spectral marks and physical source cost. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ

private theorem pinFrob_blockDiagonal (D : F → Matrix T T ℂ) :
    ginibreComplexFrobeniusSq (Matrix.blockDiagonal D)=∑ i, ginibreComplexFrobeniusSq (D i) := by
  have he (a b : F) (z : ℂ) : ‖if a=b then z else 0‖^2 = (if a=b then ‖z‖^2 else 0) := by split <;> simp_all
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_prod_type,Matrix.blockDiagonal_apply',he]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Finset.sum_comm

theorem crossoverSchurPinDiagonalEnergy_le_source (z : F → ℂ) (A : M) (Q : Matrix I F ℂ) (U : Matrix I T ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) (hU : Uᴴ*U=1)
    (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A
    crossoverSchurPinDiagonalEnergy C ≤ 4*((k*l:ℕ)*(∑ i, ‖z i‖^2)+(k:ℝ)/3*cost) := by
  intro C cost
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  let Z (i : F) := z i • (1:Matrix T T ℂ)-D
  have hE : crossoverSchurPinDiagonalEnergy C = 2*∑ i, ginibreComplexFrobeniusSq (Z i) := by
    change ginibreComplexFrobeniusSq (Matrix.blockDiagonal Z)+
      ginibreComplexFrobeniusSq (Matrix.blockDiagonal (fun i ↦ (Z i)ᴴ)) = _
    simp only [pinFrob_blockDiagonal,ginibreComplexFrobeniusSq_adj,two_mul]
  have hD : ginibreComplexFrobeniusSq D≤(1/3)*cost := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re]
    exact (trace_re_schurFlagCompressionGram_le U hU (ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A)).trans_eq
      (trace_re_ginibreRingAmbientFlagMean_adjoint_mul Q A hCov)
  have hi (i : F) : ginibreComplexFrobeniusSq (Z i) ≤ 2*((k*l:ℕ)*‖z i‖^2+(1/3)*cost) := by
    have hh := ginibreComplexFrobeniusSq_add_le (z i • (1:Matrix T T ℂ)) (-D)
    have hn : ginibreComplexFrobeniusSq (-D)=ginibreComplexFrobeniusSq D := by simp [ginibreComplexFrobeniusSq]
    have hs : ginibreComplexFrobeniusSq (z i • (1:Matrix T T ℂ))=‖z i‖^2*ginibreComplexFrobeniusSq (1:Matrix T T ℂ) := by
      simp [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    rw [hn,hs,show ginibreComplexFrobeniusSq (1:Matrix T T ℂ)=(k*l:ℕ) by simp [ginibreComplexFrobeniusSq_eq_trace_re]] at hh
    dsimp only [Z]
    rw [sub_eq_add_neg]
    linarith only [hh,hD]
  rw [hE]
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) ↦ hi i)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

/-- The inverse bound in the microscopic Schur estimate follows from the
two neighboring unitary increments on the angular chart. -/
theorem crossoverSchurPin_angularInverse_le [Nonempty F] (hL : 3≤l+1)
    (Y : J → ComplexUnitary F) (i : J)
    (h : ‖((Y ((finRotate (l+1)).symm i))⁻¹*Y i).val-1‖ +
      ‖((Y (finRotate (l+1) i))⁻¹*Y i).val-1‖ ≤ 1) :
    ‖(ginibreRingAngularLower Y i)⁻¹‖ ≤ (5/3:ℝ) := by
  let Γ := ginibreRingRadialAngularFactor Y i
  obtain ⟨hu,hd⟩ := ginibreRadialAngular_inverse_and_norm_le hL Y i
    (norm_nonneg _) (norm_nonneg _) h le_rfl le_rfl
  have he : (ginibreRingAngularLower Y i)⁻¹ = (Y i).val*Γ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hu
  rw [he]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_coe_unitary,one_mul]
  have ht : ‖Γ⁻¹‖ ≤ ‖Γ⁻¹-1‖+1 := by
    simpa using norm_add_le (Γ⁻¹-1) (1:M)
  change ‖Γ⁻¹-1‖ ≤ _ at hd
  linarith only [ht,hd,h]

theorem crossoverSchurPinHS_radialShift_le [Nonempty F] (z : F → ℂ) (Y : J → ComplexUnitary F) (i : J) :
    crossoverSchurPinHS (-(ginibreRingRadialShift z Y i)) ≤
      Real.sqrt (k:ℝ)*‖Matrix.diagonal z‖^2*‖(ginibreRingAngularLower Y i)⁻¹‖ := by
  let Z := Matrix.diagonal z
  let S := ginibreRingRadialShift z Y i
  have hF := ginibreComplexFrobeniusSq_mul_le S (1:M)
  rw [Matrix.mul_one,show ginibreComplexFrobeniusSq (1:M)=(k:ℝ) by simp [ginibreComplexFrobeniusSq_eq_trace_re]] at hF
  have hU : ‖(Y i).valᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose _).trans (CStarRing.norm_coe_unitary (Y i))
  have hs : ‖S‖ ≤ ‖Z‖^2*‖(ginibreRingAngularLower Y i)⁻¹‖ := by
    change ‖Z*_ * Zᴴ * (Y i).valᴴ‖ ≤ _
    apply (norm_mul_le _ _).trans
    rw [hU,mul_one]
    apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
    ring
  change Real.sqrt (ginibreComplexFrobeniusSq (-S)) ≤ _
  rw [show ginibreComplexFrobeniusSq (-S)=ginibreComplexFrobeniusSq S by simp [ginibreComplexFrobeniusSq]]
  apply (Real.sqrt_le_sqrt hF).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ (‖Z‖^2*‖(ginibreRingAngularLower Y i)⁻¹‖)*Real.sqrt (k:ℝ) := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by ring

end NHBandPoisson
