module

public import NHBandPoisson.CrossoverCompressionFreeze
public import NHBandPoisson.GinibreResidualBlockNorms
public import NHBandPoisson.GinibreCompressionReindex
public import NHBandPoisson.GinibreSchurNormTest

/-! For a sparse local factor followed by a Volterra transfer, small
inverse differences control the trace as well as the Hilbert--Schmidt
term in the normalized compression. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I⊕I) (I⊕I) ℂ
local notation "HS" => ginibreComplexFrobeniusSq

omit [DecidableEq I] in
private theorem ring_block_sums_of_full (A : N) {C : ℝ}
    (hR : ∀ i, (∑ j, ‖A i j‖)≤C) (hC : ∀ j, (∑ i, ‖A i j‖)≤C) :
    (∀ j, (∑ i, ‖A.toBlocks₂₁ i j‖)≤C) ∧ (∀ i, (∑ j, ‖A.toBlocks₁₂ i j‖)≤C) := by
  refine ⟨fun j ↦ ?_,fun i ↦ ?_⟩
  · have h := hC (.inl j)
    rw [Fintype.sum_sum_type] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans h
  · have h := hR (.inl i)
    rw [Fintype.sum_sum_type] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans h

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 3100000 in
theorem norm_ginibreSparseCompressionRatio_sub_le
    (A B : N) (hA : IsUnit A.det) (hB : IsUnit B.det) (U : ComplexUnitary (I⊕I)) (e : F⊕J≃I⊕I)
    (D V : M) (s : ℕ) (hSparse : ∀ i, ((Finset.univ : Finset I).filter (fun j ↦ D i j≠0)).card≤s)
    {b C P ε : ℝ} (hb : 0≤b) (hC : 0≤C) (hP : 0≤P) (hε : 0≤ε)
    (hBound : ∀ i j,‖V i j‖≤b)
    (hScale : 4*(Fintype.card I:ℝ)*(s:ℝ)*b^2*(Dᴴ*D).trace.re≤P^2)
    (hAR : ∀ i,(∑ j,‖A⁻¹ i j‖)≤C) (hAC : ∀ j,(∑ i,‖A⁻¹ i j‖)≤C)
    (hBR : ∀ i,(∑ j,‖B⁻¹ i j‖)≤C) (hBC : ∀ j,(∑ i,‖B⁻¹ i j‖)≤C)
    (hER : ∀ i,(∑ j,‖(B⁻¹-A⁻¹) i j‖)≤ε) (hEC : ∀ j,(∑ i,‖(B⁻¹-A⁻¹) i j‖)≤ε)
    (hSmall : ε*P≤1) :
    let E := ginibreResidualOffDiagonal (D*V)
    let H := (2+C^2)*(Fintype.card F:ℝ)+C^2*P^2
    let f (T : N) := ((U.valᴴ*(T+E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det/T.det
    ‖f B-f A‖≤ε*(Real.exp (C*P+4*H+1)*Real.sqrt ((Fintype.card F:ℝ)+P^2)+
      (2*Real.exp (C*P+H/2))*P) := by
  intro E H f
  let A₀ := A.submatrix e e
  let B₀ := B.submatrix e e
  let E₀ := E.submatrix e e
  let U₀ := ginibreUnitaryReindex e.symm U
  have hA₀ : IsUnit A₀.det := by simpa only [A₀,Matrix.det_submatrix_equiv_self] using hA
  have hB₀ : IsUnit B₀.det := by simpa only [B₀,Matrix.det_submatrix_equiv_self] using hB
  have hHS : HS E≤P^2 := by
    have h := ginibreComplexFrobeniusSq_sparseOffDiagonal_le D V s hSparse hb hBound
    have hEn : 0≤(Dᴴ*D).trace.re := by
      rw [← ginibreComplexFrobeniusSq_eq_trace_re]
      exact ginibreComplexFrobeniusSq_nonneg _
    have hNonneg : 0≤(Fintype.card I:ℝ)*(s:ℝ)*b^2*(Dᴴ*D).trace.re := by positivity
    exact h.trans (by nlinarith only [hScale,hNonneg])
  have hTrace (K : N) {K₀ : ℝ} (hK : 0≤K₀) (hKR : ∀ i,(∑ j,‖K i j‖)≤K₀)
      (hKC : ∀ j,(∑ i,‖K i j‖)≤K₀) :
      ‖(K*E).trace‖≤K₀*P := by
    obtain ⟨hCol,hRow⟩ := ring_block_sums_of_full K hKR hKC
    refine (norm_trace_mul_ginibreSparseOffDiagonal_le D V K s hSparse hb hK hBound hCol hRow).trans ?_
    apply (sq_le_sq₀ (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) (mul_nonneg hK hP)).mp
    have hEn : 0≤(Dᴴ*D).trace.re := by
      rw [← ginibreComplexFrobeniusSq_eq_trace_re]
      exact ginibreComplexFrobeniusSq_nonneg _
    have hEnergy : 0≤(Fintype.card I:ℝ)*(s:ℝ)*b^2*K₀^2*(Dᴴ*D).trace.re := by positivity
    rw [mul_pow,Real.sq_sqrt hEnergy,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hScale (sq_nonneg K₀)]
  have hInv (K : N) {K₀ : ℝ} (hK : 0≤K₀) (hKR : ∀ i,(∑ j,‖K i j‖)≤K₀)
      (hKC : ∀ j,(∑ i,‖K i j‖)≤K₀) : ‖K‖≤K₀ :=
    (l2_norm_le_ginibreComplexSchurTest K hK hK hKR hKC).trans_eq (by rw [← sq,Real.sqrt_sq hK])
  have hT (K : N) : ‖(((K.submatrix e e)⁻¹)*E₀).trace‖=‖(K⁻¹*E).trace‖ := by
    simp only [E₀,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
  have hDiff : B₀⁻¹-A₀⁻¹=(B⁻¹-A⁻¹).submatrix e e := by
    change (B.submatrix e e)⁻¹-(A.submatrix e e)⁻¹=(B⁻¹-A⁻¹).submatrix e e
    rw [Matrix.inv_submatrix_equiv,Matrix.inv_submatrix_equiv]
    rfl
  have hTD : ‖((B₀⁻¹-A₀⁻¹)*E₀).trace‖=‖((B⁻¹-A⁻¹)*E).trace‖ := by
    change ‖((B₀⁻¹-A₀⁻¹)*(E.submatrix e e)).trace‖=_
    rw [hDiff,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
  have hOp (K : N) : ‖(K.submatrix e e)⁻¹‖=‖K⁻¹‖ := by
    simp only [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv]
  have hOpD : ‖B₀⁻¹-A₀⁻¹‖=‖B⁻¹-A⁻¹‖ := by
    rw [hDiff,ginibreL2OperatorNorm_submatrix_equiv]
  have hDep : HS E₀≤P^2 := by simpa only [E₀,ginibreComplexFrobeniusSq_submatrix_equiv] using hHS
  have hK (K : Matrix (F⊕J) (F⊕J) ℂ) (hKinv : ‖K⁻¹‖≤C) (hKT : ‖(K⁻¹*E₀).trace‖≤C*P) :
      (ginibreNormalizedBorderMain K E₀ (ginibreNormalFrame U₀) 1).trace.re≤C*P ∧
      HS (ginibreNormalizedBorderMain K E₀ (ginibreNormalFrame U₀) 1)≤H := by
    refine ⟨?_,?_⟩
    · rw [trace_ginibreNormalizedBorderMain,one_mul,Complex.add_re,Complex.neg_re,Complex.natCast_re]
      have hReal : -(Fintype.card F:ℝ)+(K⁻¹*E₀).trace.re≤‖(K⁻¹*E₀).trace‖ := by
        linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card F),Complex.re_le_norm (K⁻¹*E₀).trace]
      exact hReal.trans hKT
    · refine (ginibreComplexFrobeniusSq_ginibreNormalizedBorderMain_le K E₀ U₀ 1).trans ?_
      simp only [norm_one,one_pow,one_mul,H]
      have hSq := pow_le_pow_left₀ (norm_nonneg (K⁻¹)) hKinv 2
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hSq 2) (Nat.cast_nonneg _))
        (mul_le_mul hSq hDep (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _))
  obtain ⟨hTa,hHa⟩ := hK A₀ ((hOp A).trans_le (hInv A⁻¹ hC hAR hAC))
    ((hT A).trans_le (hTrace A⁻¹ hC hAR hAC))
  obtain ⟨hTb,hHb⟩ := hK B₀ ((hOp B).trans_le (hInv B⁻¹ hC hBR hBC))
    ((hT B).trans_le (hTrace B⁻¹ hC hBR hBC))
  have hT' : ‖(1:ℂ)*((B₀⁻¹-A₀⁻¹)*E₀).trace‖≤ε*P := by
    rw [one_mul,hTD]
    exact hTrace (B⁻¹-A⁻¹) hε hER hEC
  have hMain := norm_ginibreNormalizedCompression_sub_le A₀ B₀ E₀ U₀ 1 hA₀ hB₀ hTa hTb hHa hHb
    (hT'.trans hSmall)
  have hRead (K : N) :
      (((U₀.valᴴ*(K.submatrix e e+(1:ℂ) • E₀)*U₀.val).submatrix Sum.inr Sum.inr).det)/(K.submatrix e e).det=
      f K := by
    have hU₀ : U₀.val=U.val.submatrix e e := rfl
    have hE₀ : K.submatrix e e+(1:ℂ) • E₀=(K+E).submatrix e e := by simp only [one_smul]; rfl
    simp only [f,hU₀,hE₀,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_submatrix,Matrix.det_submatrix_equiv_self]
  change ‖(((U₀.valᴴ*(B₀+(1:ℂ) • E₀)*U₀.val).submatrix Sum.inr Sum.inr).det)/B₀.det-
    (((U₀.valᴴ*(A₀+(1:ℂ) • E₀)*U₀.val).submatrix Sum.inr Sum.inr).det)/A₀.det‖≤_ at hMain
  rw [show B₀=B.submatrix e e from rfl,show A₀=A.submatrix e e from rfl,hRead,hRead] at hMain
  refine hMain.trans ?_
  simp only [norm_one,one_pow,one_mul]
  have hOD := hOpD.trans_le (hInv (B⁻¹-A⁻¹) hε hER hEC)
  calc
    _ ≤ Real.exp (C*P+4*H+1)*(ε*Real.sqrt ((Fintype.card F:ℝ)+P^2))+
      (2*Real.exp (C*P+H/2))*(ε*P) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul hOD (Real.sqrt_le_sqrt (add_le_add_right hDep _)) (Real.sqrt_nonneg _) hε) (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hT') (by positivity))
    _ = _ := by ring

end NHBandPoisson
