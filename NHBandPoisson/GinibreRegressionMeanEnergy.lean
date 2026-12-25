module

public import NHBandPoisson.GinibreSupportedFlagFactors
public import NHBandPoisson.GinibreWeightedCovarianceTrace

/-! The exact ambient energy of the Gaussian regression mean and its compression bound. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J] [DecidableEq I] {k : ℕ}
local notation "M" => Matrix I I ℂ
local notation "V" => Matrix I (Fin k) ℂ
local notation "Z" => Matrix (Fin k) (Fin k) ℂ

def ginibreAmbientFlagMean (E Λ : J → M) (Q : V) (A : Z) : M :=
  ∑ i, E i * (Q*A) * ((flagConstraintCovariance (Λ i) Q)⁻¹ * Qᴴ * Λ i)

def ginibreFlagMeanCost (E Λ : J → M) (Q : V) (A : Z) : ℝ :=
  ∑ i, (Aᴴ * (Qᴴ*E i*Q) * A * (flagConstraintCovariance (Λ i) Q)⁻¹).trace.re

theorem ginibreAmbientFlagMean_mul_frame
    (E Λ : J → M) (Q : V) (A : Z)
    (he : (∑ i, E i)=1)
    (hC : ∀ i, IsUnit (flagConstraintCovariance (Λ i) Q).det) :
    ginibreAmbientFlagMean E Λ Q A*Q=Q*A := by
  have hTerm (i : J) : ((flagConstraintCovariance (Λ i) Q)⁻¹*Qᴴ*Λ i)*Q=1 := by
    calc
      _ = (flagConstraintCovariance (Λ i) Q)⁻¹*flagConstraintCovariance (Λ i) Q := by
        unfold flagConstraintCovariance
        simp only [Matrix.mul_assoc]
      _ = _ := Matrix.nonsing_inv_mul _ (hC i)
  unfold ginibreAmbientFlagMean
  rw [Matrix.sum_mul]
  have h (i : J) :
      (E i*(Q*A)*((flagConstraintCovariance (Λ i) Q)⁻¹*Qᴴ*Λ i))*Q=E i*(Q*A) := by
    rw [Matrix.mul_assoc _ _ Q,hTerm,Matrix.mul_one]
  simp only [h]
  rw [← Matrix.sum_mul,he,Matrix.one_mul]

set_option maxHeartbeats 4500000 in
/-- The block regression mean has squared Hilbert–Schmidt norm equal to the scaled Schur cost. -/
theorem trace_re_ginibreAmbientFlagMean_adjoint_mul
    (E Λ : J → M) (Q : V) (A : Z) (t : ℝ)
    (he : ∀ i, (E i).IsHermitian) (he' : ∀ i, E i*E i=E i)
    (hOrth : ∀ i j, i≠j → E i*E j=0)
    (hΛ : ∀ i, (Λ i).IsHermitian) (hΛ' : ∀ i, Λ i*Λ i=(t:ℂ) • Λ i)
    (hC : ∀ i, (flagConstraintCovariance (Λ i) Q).PosDef) :
    let M₀ := ginibreAmbientFlagMean E Λ Q A
    (M₀ᴴ*M₀).trace.re = t*ginibreFlagMeanCost E Λ Q A := by
  classical
  let C (i : J) := flagConstraintCovariance (Λ i) Q
  let K (i : J) := Q*A*(C i)⁻¹*Qᴴ*Λ i
  let H (i : J) := E i * K i
  have hMean : ginibreAmbientFlagMean E Λ Q A = ∑ i, H i := by
    simp only [ginibreAmbientFlagMean,H,K,C,Matrix.mul_assoc]
  intro M₀
  change ((ginibreAmbientFlagMean E Λ Q A)ᴴ*ginibreAmbientFlagMean E Λ Q A).trace.re = _
  rw [hMean]
  have hPair (i j : J) : (H i)ᴴ*H j = if i=j then (H i)ᴴ*H i else 0 := by
    by_cases h : i=j
    · subst j; simp
    · rw [ite_eq_right h]
      simp only [H,Matrix.conjTranspose_mul,(he i).eq,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (E i) (E j),hOrth i j h,Matrix.zero_mul,Matrix.mul_zero]
  have hDiag (i : J) :
      ((H i)ᴴ*H i).trace.re = t*(Aᴴ*(Qᴴ*E i*Q)*A*(C i)⁻¹).trace.re := by
    let L := Aᴴ*(Qᴴ*E i*Q)*A
    let D := (Λ i)*Q*(C i)⁻¹
    let F := L*(C i)⁻¹*Qᴴ*(Λ i)
    have hh : (C i)⁻¹ᴴ = (C i)⁻¹ := (hC i).isHermitian.inv.eq
    have hs (B : M) : E i*(E i*B) = E i*B := by rw [← Matrix.mul_assoc,he']
    have hSym : (H i)ᴴ*H i = D*F := by
      simp only [H,K,D,F,L,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        (hΛ i).eq,(he i).eq,hh,Matrix.mul_assoc,hs]
    have hMiddle : Qᴴ*(Λ i*Λ i)*Q = (t:ℂ) • C i := by
      rw [hΛ' i,Matrix.mul_smul,Matrix.smul_mul]
      rfl
    have hRight : F*D = (t:ℂ) • (L*(C i)⁻¹) := by
      have hInv : IsUnit (C i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hC i).isUnit
      calc
        _ = L*((C i)⁻¹*(Qᴴ*(Λ i*Λ i)*Q)*(C i)⁻¹) := by simp only [F,D,Matrix.mul_assoc]
        _ = _ := by
          rw [hMiddle,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
            Matrix.nonsing_inv_mul _ hInv,Matrix.one_mul]
    rw [hSym,Matrix.trace_mul_comm D F,hRight,Matrix.trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Matrix.conjTranspose_sum,Matrix.sum_mul]
  have hSum (i : J) : (H i)ᴴ*(∑ j, H j) = (H i)ᴴ*H i := by
    rw [Matrix.mul_sum]
    calc
      _ = ∑ j : J, if i=j then (H i)ᴴ*H i else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hPair i j
      _ = _ := by simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [hSum,Matrix.trace_sum,Complex.re_sum,hDiag,ginibreFlagMeanCost,C,Finset.mul_sum]

omit [Fintype J] in
theorem trace_re_schurFlagCompressionGram_le (U : Matrix I P ℂ) [DecidableEq P]
    (hU : Uᴴ*U=1) (A : M) :
    let D := Uᴴ*A*U
    (Dᴴ*D).trace.re ≤ (Aᴴ*A).trace.re := by
  let P₀ := U*Uᴴ
  let B := 1-P₀
  have hP : P₀ᴴ=P₀ := by simp only [P₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hPP : P₀*P₀=P₀ := by
    unfold P₀
    rw [Matrix.mul_assoc U Uᴴ,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
  have hB : B.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self B
    change ((1-P₀)ᴴ*(1-P₀)).PosSemidef at h
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPP,sub_self,sub_zero] at h
    exact h
  let D := Uᴴ*A*U
  let F := A*U
  have hDiff : (Fᴴ*F-Dᴴ*D).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same F
    change (Fᴴ*(1-P₀)*F).PosSemidef at h
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] at h
    have hP' : Fᴴ*P₀*F=Dᴴ*D := by
      simp only [F,P₀,D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rwa [hP'] at h
  have h1 : (Dᴴ*D).trace.re ≤ (Fᴴ*F).trace.re := by
    have h := (Complex.nonneg_iff.mp hDiff.trace_nonneg).1
    rwa [Matrix.trace_sub,Complex.sub_re,sub_nonneg] at h
  have hTF : (Fᴴ*F).trace = ((Aᴴ*A)*P₀).trace := by
    calc
      _ = (Uᴴ*((Aᴴ*A)*U)).trace := by simp only [F,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm Uᴴ,Matrix.mul_assoc]
  have h2 : (Fᴴ*F).trace.re ≤ (Aᴴ*A).trace.re := by
    have h := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre (Aᴴ*A) B
      (Matrix.posSemidef_conjTranspose_mul_self A) hB)).1
    change 0 ≤ ((Aᴴ*A)*(1-P₀)).trace.re at h
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,sub_nonneg,← hTF] at h
    exact h
  exact h1.trans h2

/-- Compressing the ambient mean preserves the Schur-cost upper bound. -/
theorem trace_re_ginibreProjectedFlagMean_adjoint_mul_le [DecidableEq P]
    (E Λ : J → M) (Q : V) (U : Matrix I P ℂ) (A : Z) (t : ℝ)
    (hU : Uᴴ*U=1) (he : ∀ i, (E i).IsHermitian) (he' : ∀ i, E i*E i=E i)
    (hOrth : ∀ i j, i≠j → E i*E j=0)
    (hΛ : ∀ i, (Λ i).IsHermitian) (hΛ' : ∀ i, Λ i*Λ i=(t:ℂ) • Λ i)
    (hC : ∀ i, (flagConstraintCovariance (Λ i) Q).PosDef) :
    let D := ginibreProjectedFlagMean E Λ Q U A
    (Dᴴ*D).trace.re ≤ t*ginibreFlagMeanCost E Λ Q A := by
  exact (trace_re_schurFlagCompressionGram_le U hU (ginibreAmbientFlagMean E Λ Q A)).trans_eq
    (trace_re_ginibreAmbientFlagMean_adjoint_mul E Λ Q A t he he' hOrth hΛ hΛ' hC)

end NHBandPoisson
