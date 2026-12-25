module

public import NHBandPoisson.CrossoverDefectRowInterpolation
public import NHBandPoisson.CrossoverDefectRowRadius
public import NHBandPoisson.CrossoverLinearRingResidualCircle

/-! Row-supported deviations of the local augmented matrix preserve
the compressed Schur growth estimate. Each damaged row pays its
interpolation factor, while the background retains its Fourier scale. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I F J : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype J] [DecidableEq J]

local notation "M" => Matrix I I ℂ

private theorem norm_bordered_det_eq_compression
    (B : M) (U : ComplexUnitary I) (e : F⊕J≃I) :
    let W := U.val.submatrix id (e ∘ Sum.inl)
    ‖(Matrix.fromBlocks B W Wᴴ (0:Matrix F F ℂ)).det‖=
      ‖((U.valᴴ*B*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ := by
  intro W
  let V := ginibreUnitaryReindex e.symm U
  let N := ginibreNormalFrame V
  let f : F⊕(F⊕J)≃I⊕F := (Equiv.sumComm F (F⊕J)).trans (e.sumCongr (Equiv.refl F))
  have hN (i : F⊕J) (j : F) : N i j=W (e i) j := by
    have hV : V.val=U.val.submatrix e e := rfl
    unfold N ginibreNormalFrame
    rw [hV,Matrix.mul_apply,Fintype.sum_sum_type]
    simp only [ginibreNormalCoordinateEmbedding,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,
      Matrix.submatrix_apply,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,
      Matrix.one_apply,mul_ite,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      W,id_eq,Function.comp_apply]
  have hBorder : (Matrix.fromBlocks B W Wᴴ (0:Matrix F F ℂ)).submatrix f f=
      ginibreNormalBorder (B.submatrix e e) N := by
    have hL (i : F) : f (.inl i)=.inr i := rfl
    have hR (i : F⊕J) : f (.inr i)=.inl (e i) := rfl
    ext (i|i) (j|j) <;> simp only [ginibreNormalBorder,Matrix.submatrix_apply,hL,hR,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,hN,Matrix.conjTranspose_apply]
  rw [← Matrix.det_submatrix_equiv_self f, hBorder, norm_det_ginibreNormalBorder]
  have hV : V.val=U.val.submatrix e e := rfl
  simp only [hV,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix]

set_option maxHeartbeats 2600000 in
theorem norm_ginibreCompression_add_defectRows_le [Nonempty I]
    (A D E : M) (U : ComplexUnitary I) (e : F⊕J≃I) (S : Finset I) (hA : IsUnit A.det)
    {C K : ℝ} (hC : 0<C) (hK : 0≤K)
    (hRow : ∀ i, (∑ j, ‖A⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i, ‖A⁻¹ i j‖)≤C)
    (hD : ∀ i∉S,∀ j,D i j=0)
    (hComp : ∀ B : M, IsUnit B.det → ‖B⁻¹‖≤2*C →
      (∀ i, (∑ j, ‖B⁻¹ i j‖)≤2*C) → (∀ j, (∑ i, ‖B⁻¹ i j‖)≤2*C) →
      ‖((U.valᴴ*(B+E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤‖B.det‖*K) :
    ‖((U.valᴴ*(A+D+E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤
      (2^S.card*‖A.det‖*K)*(∏ i∈S, (1+(crossoverDefectRowRadius C S D i)⁻¹)) := by
  let W := U.val.submatrix id (e ∘ Sum.inl)
  let B (w : I→ℂ) := A+Matrix.diagonal w*D
  let f (w : I→ℂ) :=
    (crossoverBorderedSourcePolynomial ((A+E)+Matrix.diagonal w*D) 0 W Wᴴ).coeff 0
  let r := crossoverDefectRowRadius C S D
  have hEval (w : I→ℂ) : ‖f w‖=
      ‖((U.valᴴ*(B w+E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ := by
    unfold f
    rw [Polynomial.coeff_zero_eq_eval_zero,eval_crossoverBorderedSourcePolynomial,zero_smul,add_zero]
    have hB : A+E+Matrix.diagonal w*D=B w+E := by unfold B; abel
    rw [hB]
    exact norm_bordered_det_eq_compression (B w+E) U e
  have hAff (i : I) (v : I→ℂ) : ∃ a b : ℂ, ∀ z, f (Function.update v i z)=a+z*b :=
    crossoverBorderedSourcePolynomial_coeff_affine_row (A+E) D 0 W Wᴴ 0 i v
  have hCircle (w : I→ℂ) (hw : ∀ i∈S, ‖w i‖=r i) : ‖f w‖≤2^S.card*‖A.det‖*K := by
    obtain ⟨hBW,hInv,hRB,hCB,hDet⟩ := crossoverDefectRowPerturbation_sums_le A D S hA hC hRow hCol hD w hw
    rw [hEval]
    exact (hComp (B w) hBW hInv hRB hCB).trans (mul_le_mul_of_nonneg_right hDet hK)
  have h := norm_separately_affine_le_prod f hAff S r (crossoverDefectRowRadius_pos hC S D)
    (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun w hw _ ↦ hCircle w hw)
  have hOne : Matrix.diagonal (fun _ : I ↦ (1:ℂ))=1 := Matrix.diagonal_one
  rw [hEval,show B (fun _ ↦ 1)=A+D by unfold B; rw [hOne,Matrix.one_mul]] at h
  exact h

local notation "I[" n "," k "]" => (Fin (n+1) × (Fin (k+1) × Fin (k+1)))
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" n "," k "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "Z[" n "," k "]" => (I[n,k]⊕I[n,k])
local notation "N[" n "," k "]" => Matrix (Z[n,k]) (Z[n,k]) ℂ

set_option maxHeartbeats 4000000 in
theorem exists_norm_det_ginibreSparseRingResidual_defectRows_le (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0≤β) (hτ : 0≤τ) (hC : 0<C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ,0<b ∧ ∃ K : ℝ,0≤K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ}, b≤n+1 →
      ∀ (x : X[n,k]) (M₁ : Matrix I[n,k] I[n,k] ℂ)
      (A D : N[n,k]) (S : Finset (Z[n,k])) (U : ComplexUnitary (Z[n,k])) (e : F⊕J≃Z[n,k]),
      (∀ i, ((Finset.univ : Finset I[n,k]).filter (fun j ↦ M₁ i j ≠ 0)).card ≤ 3*(k+1)*(k+1)) →
      x∈ginibreFrameClippingBox β → IsUnit A.det →
      (∀ i, (∑ j, ‖A⁻¹ i j‖)≤C) → (∀ j, (∑ i, ‖A⁻¹ i j‖)≤C) →
      (∀ i∉S,∀ j,D i j=0) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g))
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+D+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤
        (2^S.card*‖A.det‖*Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*((n+1:ℝ)*ginibreComplexFrobeniusSq M₁)))*
          (∏ i∈S, (1+(crossoverDefectRowRadius C S D i)⁻¹)) := by
  obtain ⟨b,hb,K,hK,H⟩ := exists_norm_det_ginibreSparseRingResidual_circle_le_linear_reserve
    k hβ hτ (C:=2*C) (mul_nonneg two_pos.le hC.le) hθ f
  refine ⟨b,hb,K,hK,?_⟩
  intro F J _ _ _ _ _ hf n hbN x M₁ A D S U e hSparse hx hA hRow hCol hD g E j ω
  apply norm_ginibreCompression_add_defectRows_le A D (ω • E) U e S hA hC (Real.exp_nonneg _) hRow hCol hD
  intro B hB hInv hRB hCB
  exact H hf hbN x M₁ B U e hSparse hx hB hInv
    (fun j ↦ (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ norm_nonneg (B⁻¹ (.inl i) (.inl j)))).trans
      (by simpa only [Fintype.sum_sum_type,Matrix.toBlocks₂₁,Matrix.of_apply] using hCB (.inl j)))
    (fun i ↦ (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ norm_nonneg (B⁻¹ (.inl i) (.inl j)))).trans
      (by simpa only [Fintype.sum_sum_type,Matrix.toBlocks₁₂,Matrix.of_apply] using hRB (.inl i))) ω

theorem exists_norm_det_ginibreRingResidual_defectRows_le (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0≤β) (hτ : 0≤τ) (hC : 0<C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ,0<b ∧ ∃ K : ℝ,0≤K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ},3≤n+1 → b≤n+1 →
      ∀ (x : X[n,k]) (Q : Matrix (Fin (n+1)×F[k]) (F[k]) ℂ) (T Z : M[k]) (ε : ℝ)
      (A D : N[n,k]) (S : Finset (Z[n,k])) (U : ComplexUnitary (Z[n,k])) (e : F⊕J≃Z[n,k]),
      x∈ginibreFrameClippingBox β → IsUnit A.det →
      (∀ i, (∑ j, ‖A⁻¹ i j‖)≤C) → (∀ j, (∑ i, ‖A⁻¹ i j‖)≤C) →
      (∀ i∉S,∀ j,D i j=0) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*
        ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g))
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+D+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤
        (2^S.card*‖A.det‖*Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε))*
          (∏ i∈S, (1+(crossoverDefectRowRadius C S D i)⁻¹)) := by
  obtain ⟨b, hb, K, hK, hBound⟩ := exists_norm_det_ginibreSparseRingResidual_defectRows_le k hβ hτ hC hθ f
  refine ⟨b, hb, K, hK, ?_⟩
  intro F J _ _ _ _ _ hf n hn hbN x Q T Z ε A D S U e hx hA hRow hCol hD g E j ω
  have h := hBound hf hbN x (ginibreRingResidualBySite Q T Z ε) A D S U e
    (card_ginibreRingResidualBySite_row_support_le hn Q T Z ε) hx hA hRow hCol hD ω
  simpa only [ginibreRingResidualScaleSq, ginibreComplexFrobeniusSq_eq_trace_re, Nat.cast_succ] using h

end NHBandPoisson
