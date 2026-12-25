module

public import NHBandPoisson.GinibreRingResidualTransfers
public import NHBandPoisson.GinibrePhysicalConeFrameReadout
public import NHBandPoisson.GinibreRingFrameModeReadout
public import NHBandPoisson.GinibreFrameTensorNormalization
public import NHBandPoisson.GinibrePhysicalFrameVolterra
public import NHBandPoisson.GinibreRingAmplitudeComplement
public import NHBandPoisson.CrossoverCausalSource

/-! Away from the cut and the causal diagonal, the three neighbors in
the physical Schur regression share the same causal indicator. The
special residual then acts by its exact compression to the flag
amplitude columns. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => J×P
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J×F) F ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def ginibreRingCausalAmplitude (Q : V) : Matrix N P ℂ :=
  fun i ↦ (ginibreRingBlockRows Q i.1 ⊗ₖ (1:M)) i.2

theorem ginibreRingResidualBySite_mul_causalAmplitude
    (Q : V) (T D : M) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    ginibreRingResidualBySite Q T D ε*ginibreRingCausalAmplitude Q =
      ginibreRingCausalAmplitude Q*((1:M) ⊗ₖ ((ε:ℂ) • D)-T ⊗ₖ (1:M)) := by
  let e := (Equiv.prodAssoc J F F).symm
  have hV : ginibreRingCausalAmplitude Q=(Q ⊗ₖ (1:M)).submatrix e id := rfl
  rw [hV,ginibreRingResidualBySite,Matrix.submatrix_mul_equiv,
    ginibreRingResidualBlock_mul_frame Q T D ε hC]
  rfl

theorem ginibreRingResidualBySite_apply_eq_zero_of_nonadjacent
    (Q : V) (T D : M) (ε : ℝ) (i j : N) (h : ¬Adjacent i.1 j.1) :
    ginibreRingResidualBySite Q T D ε i j=0 :=
  ginibreRingResidualBlock_apply_eq_zero Q T D ε _ _ h

def ginibreRingCutAmplitudeTransfer (Q : V) : Matrix N N ℂ :=
  fun i j ↦ if j.1 < i.1 then
    ((ginibreRingBlockRows Q i.1 ⊗ₖ (1:M))*(ginibreRingBlockRows Q j.1 ⊗ₖ (1:M))⁻¹) i.2 j.2 else 0

theorem ginibreRingResidualBySite_mul_cutAmplitudeTransfer_of_order
    (Q : V) (T D : M) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    (i j : N) (hOrd : ∀ p : J, Adjacent i.1 p → (j.1 < p ↔ j.1 < i.1)) :
    let S := (1:M) ⊗ₖ ((ε:ℂ) • D)-T ⊗ₖ (1:M)
    let A (t : J) := ginibreRingBlockRows Q t ⊗ₖ (1:M)
    (ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q) i j =
      if j.1 < i.1 then ((A i.1*S)*(A j.1)⁻¹) i.2 j.2 else 0 := by
  intro S A
  let B := ginibreRingResidualBySite Q T D ε
  let U := ginibreRingCutAmplitudeTransfer Q
  let P₀ := ginibreRingCausalAmplitude Q
  change (B*U) i j=_
  by_cases h : j.1 < i.1
  · rw [ite_eq_left h]
    have hRewrite : (B*U) i j=(B*(P₀*(A j.1)⁻¹)) i j.2 := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : Adjacent i.1 s.1
      · have hCausal := (hOrd s.1 hs).mpr h
        simp only [U,ginibreRingCutAmplitudeTransfer,ite_eq_left hCausal]
        rfl
      · have hZ := ginibreRingResidualBySite_apply_eq_zero_of_nonadjacent Q T D ε i s hs
        simp only [B,hZ,zero_mul]
    rw [hRewrite,← Matrix.mul_assoc,show B*P₀=P₀*S from
      ginibreRingResidualBySite_mul_causalAmplitude Q T D ε hC]
    rfl
  · rw [ite_eq_right h,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : Adjacent i.1 s.1
    · have hCausal := mt (hOrd s.1 hs).mp h
      simp only [U,ginibreRingCutAmplitudeTransfer,ite_eq_right hCausal,mul_zero]
    · have hZ := ginibreRingResidualBySite_apply_eq_zero_of_nonadjacent Q T D ε i s hs
      simp only [B,hZ,zero_mul]

set_option maxHeartbeats 3500000 in
theorem ginibreRingCutAmplitudeTransfer_eq_physical (x : X) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let g (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    ginibreRingCutAmplitudeTransfer Q =
      ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g) := by
  intro Q g
  let t := ginibreRingFrameNormalScale l
  let H := ginibreFramePhysicalPrefix x
  let A := ginibreFrameAnchoredPrefix x
  have ht : t≠0 := ginibreRingFrameNormalScale_ne_zero l
  have hA (i : J) : ginibreRingBlockRows Q i=t • (H i)ᴴ := rfl
  have hBlock (i : J) : ginibreTransferPrefix g i=A i := ginibreTransferPrefix_eq_actualTangentPrefix x i
  have hDet (j : J) : IsUnit (H j)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact (ginibreFramePhysicalPrefix_isUnit_det x j).star
  let _ : Invertible t := invertibleOfNonzero ht
  ext i j
  by_cases h : j.1 < i.1
  · rw [ginibreTensorCutVolterra_apply]
    simp only [ginibreRingCutAmplitudeTransfer,ginibreCutVolterraMatrix,ite_eq_left h,hA]
    rw [Matrix.inv_kronecker,inv_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.inv_smul (H j.1)ᴴ t (hDet j.1),
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,invOf_eq_inv, mul_inv_cancel₀ ht,one_smul]
    rw [← Matrix.conjTranspose_nonsing_inv,← Matrix.conjTranspose_mul,
      ginibreFramePhysicalPrefix_relative,Matrix.conjTranspose_mul,
      hBlock,hBlock]
    rfl
  · change (if j.1 < i.1 then _ else (0:ℂ))=(if j.1 < i.1 then _ else 0)
    rw [ite_eq_right h,ite_eq_right h]


theorem crossoverCausalOrder_of_off_exceptionalCuts {i e : J}
    (h : (i,e)∉crossoverSourceExceptionalCuts (l+1)) :
    ∀ j : J, Adjacent i j → (e < j ↔ e < i) := by
  have hFirst : (i:ℕ)≠0 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hi⟩)
  have hLast : (i:ℕ)+1≠l+1 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl hi)⟩)
  have he₀ : (e:ℕ)≠i.val := fun he ↦
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inl (Fin.ext he)))⟩)
  have he₁ : (e:ℕ)+1≠i.val := fun he ↦
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inr he))⟩)
  intro j hj
  change e.val < j.val ↔ e.val < i.val
  rcases hj with rfl|hNext|hPrev
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)] at hNext
    omega
  · by_cases hL : (j:ℕ)+1=l+1
    · rw [hL,Nat.mod_self] at hPrev
      exact (hFirst hPrev.symm).elim
    · rw [Nat.mod_eq_of_lt (by omega)] at hPrev
      omega

def ginibreRingCausalAmplitudeResidual (Q : V) (T D : M) (ε : ℝ) : Matrix N N ℂ :=
  let S := (1:M) ⊗ₖ ((ε:ℂ) • D)-T ⊗ₖ (1:M)
  let A (i : J) := ginibreRingBlockRows Q i ⊗ₖ (1:M)
  fun i j ↦ if j.1 < i.1 then ((A i.1*S)*(A j.1)⁻¹) i.2 j.2 else 0

theorem ginibreRingPhysicalCausalResidual_eq_off_exceptionalCuts (x : X) (hL : 3≤l+1)
    (T D : M) (ε : ℝ) (i j : N) (h : (i.1,j.1)∉crossoverSourceExceptionalCuts (l+1)) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let g (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    (ginibreRingResidualBySite Q T D ε*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)) i j=
      ginibreRingCausalAmplitudeResidual Q T D ε i j := by
  intro Q g
  change (ginibreRingResidualBySite Q T D ε*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)) i j=_
  rw [← show ginibreRingCutAmplitudeTransfer Q=ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g) from
    ginibreRingCutAmplitudeTransfer_eq_physical x]
  apply ginibreRingResidualBySite_mul_cutAmplitudeTransfer_of_order
  · exact ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l)
  · exact crossoverCausalOrder_of_off_exceptionalCuts h

theorem ginibreComplexFrobeniusSq_sub_le_of_exceptionalCuts {K : Type*} [Fintype K]
    (A B : Matrix (J×K) (J×K) ℂ) {W C : ℝ} (hW : 0<W)
    (hEq : ∀ i j, (i.1,j.1)∉crossoverSourceExceptionalCuts (l+1) → A i j=B i j)
    (hB : ∀ i j, ‖A i j-B i j‖≤C/Real.sqrt ((l+1:ℝ)*W)) :
    ginibreComplexFrobeniusSq (A-B)≤ (Fintype.card K:ℝ)^2*(4*C^2/W) := by
  let e : ((J×K)×(J×K))≃((K×K)×(J×J)) :=
    (Equiv.prodProdProdComm J K J K).trans (Equiv.prodComm _ _)
  let f (p : (J×K)×(J×K)) := ‖A p.1 p.2-B p.1 p.2‖^2
  have hSum : ginibreComplexFrobeniusSq (A-B)=∑ p,f p := by
    rw [Fintype.sum_prod_type,ginibreComplexFrobeniusSq,Finset.sum_comm]
    rfl
  have hEq' (p : K×K) :
      (∑ j : J×J,f (e.symm (p,j)))≤4*C^2/W := by
    apply crossoverSourceExceptionalCuts_sq_sum_le (by omega) hW
    · intro j hj
      change ‖A (j.1,p.1) (j.2,p.2)-B (j.1,p.1) (j.2,p.2)‖=0
      rw [hEq _ _ hj,sub_self,norm_zero]
    · intro j _
      change |‖A (j.1,p.1) (j.2,p.2)-B (j.1,p.1) (j.2,p.2)‖|≤C/Real.sqrt (((l+1:ℕ):ℝ)*W)
      rw [abs_of_nonneg (norm_nonneg _),Nat.cast_succ]
      exact hB (j.1,p.1) (j.2,p.2)
  rw [hSum,← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _p : K×K,4*C^2/W := Finset.sum_le_sum fun p _ ↦ hEq' p
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,pow_two]

end NHBandPoisson
