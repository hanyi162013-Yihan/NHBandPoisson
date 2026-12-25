module

public import NHBandPoisson.GinibreSchurFrameSourceAlgebra
public import NHBandPoisson.GinibreWeightedCovarianceTrace

/-! The two normalized mass sums cancel the linear change of the
Schur quadratic form. The remaining error is quadratic in the heights. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix I I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem norm_trace_ginibreConjugatedProduct_le (T A B : M) :
    ‖(Tᴴ*A*T*B).trace‖ ≤ ‖A‖*‖B‖*HS T := by
  have hRight : HS ((A*T)*B) ≤ ‖B‖^2*HS (A*T) := by
    rw [← ginibreComplexFrobeniusSq_adj ((A*T)*B),Matrix.conjTranspose_mul]
    simpa only [Matrix.l2_opNorm_conjTranspose,ginibreComplexFrobeniusSq_adj (A*T)] using
      ginibreComplexFrobeniusSq_mul_le Bᴴ (A*T)ᴴ
  apply le_of_sq_le_sq _ (by
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ginibreComplexFrobeniusSq_nonneg _))
  have hTrace := sq_norm_trace_mul_le_ginibreComplexFrobeniusSq Tᴴ (A*T*B)
  simp only [← Matrix.mul_assoc,ginibreComplexFrobeniusSq_adj T] at hTrace
  refine hTrace.trans ?_
  calc
    _ ≤ HS T*(‖B‖^2*HS (A*T)) :=
      mul_le_mul_of_nonneg_left hRight (ginibreComplexFrobeniusSq_nonneg _)
    _ ≤ HS T*(‖B‖^2*(‖A‖^2*HS T)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_mul_le A T) (sq_nonneg _))
        (ginibreComplexFrobeniusSq_nonneg _)
    _ = _ := by ring

private theorem ginibreSchurFrame_inv_quadratic (S : M) (hS : IsUnit S.det) :
    S⁻¹ = 1-(S-1)+(S-1)*(S-1)*S⁻¹ := by
  have h : (1-(S-1))*S=1-(S-1)*(S-1) := by noncomm_ring
  have h' := congrArg (fun A : M ↦ A*S⁻¹) h
  rw [Matrix.mul_assoc (1-(S-1)) S S⁻¹, Matrix.mul_nonsing_inv _ hS,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul] at h'
  calc
    _ = (S⁻¹-(S-1)*(S-1)*S⁻¹)+(S-1)*(S-1)*S⁻¹ := by abel
    _ = _ := by rw [← h']

theorem abs_ginibreSchurFrameCost_sub_flat_le (F S : J → M) (T : M)
    (hS : ∀ i, IsUnit (S i).det)
    (hFsum : (∑ i, F i)=(Fintype.card J:ℂ) • (1:M))
    (hSsum : (∑ i, S i)=(Fintype.card J:ℂ) • (1:M))
    {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hF : ∀ i, ‖F i-1‖ ≤ η) (hG : ∀ i, ‖S i-1‖ ≤ η)
    (hMF : ∀ i, ‖F i‖ ≤ B) (hMS : ∀ i, ‖(S i)⁻¹‖ ≤ B) :
    |ginibreSchurFrameCost F S T - (Fintype.card J:ℝ)*HS T| ≤
      (Fintype.card J:ℝ)*(1+B^2)*η^2*HS T := by
  let E (i : J) := F i-1
  let G (i : J) := S i-1
  let R (i : J) := G i*G i*(S i)⁻¹
  let K (i : J) := Tᴴ*E i*T*G i
  let V (i : J) := Tᴴ*F i*T*R i
  have hR (i : J) : ‖R i‖ ≤ η^2*B := by
    unfold R
    calc
      _ ≤ ‖G i*G i‖*‖(S i)⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖G i‖*‖G i‖)*‖(S i)⁻¹‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by
        have he : ‖G i‖*‖G i‖ ≤ η^2 := by
          simpa only [sq] using pow_le_pow_left₀ (norm_nonneg _) (hG i) 2
        exact mul_le_mul he (hMS i) (norm_nonneg _) (sq_nonneg _)
  have hsumG : ∑ i, G i=0 := by
    simp only [G,Finset.sum_sub_distrib,hSsum,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul,sub_self]
  have hLocal (i : J) : Tᴴ*F i*T*(S i)⁻¹ =
      Tᴴ*F i*T-Tᴴ*T*G i-K i+V i := by
    have hInv : (S i)⁻¹=1-G i+R i := ginibreSchurFrame_inv_quadratic _ (hS i)
    rw [hInv]
    unfold K V E
    noncomm_ring
  have hExact : ginibreSchurFramePairing F S T T -
      (Fintype.card J:ℂ)*(Tᴴ*T).trace = ∑ i, ((V i).trace-(K i).trace) := by
    have hSum₁ : (∑ i, Tᴴ*F i*T) = (Fintype.card J:ℂ) • (Tᴴ*T) := by
      rw [← Matrix.sum_mul,← Matrix.mul_sum,hFsum,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    have hSum₂ : (∑ i, Tᴴ*T*G i) = 0 := by rw [← Matrix.mul_sum,hsumG,Matrix.mul_zero]
    unfold ginibreSchurFramePairing
    rw [← Matrix.trace_sum]
    simp_rw [hLocal]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hSum₁,hSum₂,sub_zero,
      Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      Finset.sum_sub_distrib,Matrix.trace_sum,Matrix.trace_sum]
    ring
  rw [ginibreSchurFrameCost,ginibreComplexFrobeniusSq_eq_trace_re]
  have hReal := congrArg Complex.re hExact
  simp only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hReal
  rw [hReal]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i : J, (B*(η^2*B)*HS T + η*η*HS T) := by
      refine Finset.sum_le_sum fun i _ ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_trace_ginibreConjugatedProduct_le T (F i) (R i)).trans ?_
        gcongr
        · exact ginibreComplexFrobeniusSq_nonneg _
        · exact hMF i
        · exact hR i
      · refine (norm_trace_ginibreConjugatedProduct_le T (E i) (G i)).trans ?_
        gcongr
        · exact ginibreComplexFrobeniusSq_nonneg _
        · exact hF i
        · exact hG i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ginibreComplexFrobeniusSq_eq_trace_re]
      ring

theorem le_ginibreSchurFrameCost_of_inv_lower (F S : J → M) (T : M) (b : ℝ) (hL : ℝ)
    (hF : ∀ i, (F i).PosSemidef) (hSum : (∑ i, F i)=(hL:ℂ) • (1:M))
    (hS : ∀ i, ((S i)⁻¹-(b:ℂ) • (1:M)).PosSemidef) :
    (hL*b)*HS T ≤ ginibreSchurFrameCost F S T := by
  let F' (i : J) := Tᴴ*F i*T
  have hSum' : (∑ i, F' i)=(hL:ℂ) • (Tᴴ*T) := by
    unfold F'
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hSum,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have hLocal (i : J) : (b:ℝ)*(F' i).trace.re ≤ (F' i*(S i)⁻¹).trace.re := by
    have h := (Complex.nonneg_iff.mp
      (trace_mul_nonneg_of_posSemidef_ginibre (F' i) _ ((hF i).conjTranspose_mul_mul_same T)
        (hS i))).1
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
      smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,sub_nonneg] using h
  unfold ginibreSchurFrameCost ginibreSchurFramePairing
  rw [Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ ↦ hLocal i))
  rw [← Finset.mul_sum, ← Complex.re_sum,← Matrix.trace_sum,hSum',Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ginibreComplexFrobeniusSq_eq_trace_re]
  ring_nf
  exact le_rfl

end NHBandPoisson
