module

public import NHBandPoisson.GinibreRingResidualTransfers
public import NHBandPoisson.CrossoverVolterraLinearReserve

/-! For the original ring residual the quadratic growth coefficient on
the grade circle can be made arbitrarily small. The price is a fixed
cut count. Only a linear exponential of the greedy interval count
remains in the prefactor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "I[" n "," k "]" => (Fin (n+1) × (Fin (k+1) × Fin (k+1)))
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "U[" n "," k "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

set_option maxHeartbeats 3000000 in
theorem exists_norm_det_ginibreSparseRingResidual_circle_le_linear_reserve (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ}, b ≤ n+1 →
      ∀ (x : U[n,k]) (M : Matrix I[n,k] I[n,k] ℂ)
      (A : Matrix (I[n,k]⊕I[n,k]) (I[n,k]⊕I[n,k]) ℂ)
      (U : ComplexUnitary (I[n,k]⊕I[n,k])) (e : F⊕J≃I[n,k]⊕I[n,k]),
      (∀ i, ((Finset.univ : Finset I[n,k]).filter (fun j ↦ M i j ≠ 0)).card ≤ 3*(k+1)*(k+1)) →
      x∈ginibreFrameClippingBox β → IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)
      let E := ginibreResidualOffDiagonal (M*R)
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (K*(1+(j:ℝ))+
          θ*‖ω‖^2*((n+1:ℝ)*ginibreComplexFrobeniusSq M)) := by
  obtain ⟨B,hB,hVol⟩ := exists_ginibreFrameGreedyTransferWithin_le k hβ hτ
  let v := (k+1)*(k+1)
  let s := 3*v
  let d := (s:ℝ)*(v:ℝ)
  let S := 2*Real.sqrt (d*B^2*C^2)
  obtain ⟨b,hb,K,hK,hEst⟩ :=
    exists_norm_det_ginibreVolterraCompression_le_linear_reserve
      (C:=C) (S:=S) f s v hB.le hθ
  refine ⟨b,hb,K,hK,?_⟩
  intro F J _ _ _ _ _ hF n hbL x M A U e hSparse hx hA hInv hCol hRow g R E j ω
  let H := ginibreTensorTransferPrefix g
  let p := ginibreFrameTangentIntervalTransferLog x
  let κ₂ := (n+1:ℝ)*ginibreComplexFrobeniusSq M
  let κ := Real.sqrt κ₂
  have hH (i : Fin (n+1)) : IsUnit (H i).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact Matrix.IsUnit.kronecker
      (ginibreTransferBetweenCuts g 0 i.castSucc).isUnit isUnit_one
  have hLocal : ∀ t∈ginibreGreedyIntervalPartition p τ, ∀ {a c : Fin (n+1)},
      t.val.1.val ≤ a.val → a ≤ c → c.val ≤ t.val.2.val →
      ∀ i j, ‖ginibreVolterraSiteTransfer H c a i j‖ ≤ B := by
    intro t ht a c ha hac hc i j
    have h := (norm_ginibreTransfer_adjoint_apply_le g a.castSucc c.castSucc i.1 j.1).trans
      (hVol x hx t ht (show t.val.1 ≤ a.castSucc from ha)
        (show a.castSucc ≤ c.castSucc from hac) (show c.castSucc ≤ t.val.2 from hc))
    change ‖((ginibreTensorTransferPrefix g c)ᴴ*(ginibreTensorTransferPrefix g a)⁻¹ᴴ) i j‖ ≤ B
    simp only [ginibreTensorTransferPrefix,Matrix.inv_kronecker,inv_one,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,ginibreTransferPrefix_adjoint_mul_inv_adjoint g hac]
    change ‖(ginibreTransferBetweenCuts g a.castSucc c.castSucc).valᴴ i.1 j.1*
      (1:M[k]) i.2 j.2‖ ≤ B
    by_cases he : i.2=j.2
    · simpa only [Matrix.one_apply,ite_eq_left he,mul_one] using h
    · simpa only [Matrix.one_apply_ne he,mul_zero,norm_zero] using hB.le
  have hS (i : I[n,k]) : ((Finset.univ : Finset I[n,k]).filter (fun j ↦ M i j≠0)).card ≤ s := by
    simpa only [s,v,Nat.mul_assoc] using hSparse i
  have hCard : (Fintype.card I[n,k]:ℝ)*(s:ℝ)=(n+1:ℝ)*d := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ,s,d,v]
    ring
  have hκ : κ=Real.sqrt (((n+1:ℕ):ℝ)*ginibreComplexFrobeniusSq M) := by
    simp only [κ,κ₂,Nat.cast_succ]
  have hTrace (V : Matrix I[n,k] I[n,k] ℂ) (hV : ∀ i j, ‖V i j‖ ≤ B) :
      ‖(A⁻¹*ginibreResidualOffDiagonal (M*V)).trace‖ ≤ S*κ := by
    apply (norm_trace_mul_ginibreSparseOffDiagonal_le M V A⁻¹ s hS hB.le hC hV hCol hRow).trans_eq
    rw [hCard]
    rw [hκ,Nat.cast_succ,ginibreComplexFrobeniusSq_eq_trace_re]
    unfold S
    have hd : 0≤d*B^2*C^2 := by dsimp only [d]; positivity
    conv_rhs => rw [mul_assoc,← Real.sqrt_mul hd]
    congr 2
    ring
  have h := hEst hbL (show Fintype.card (F[k]×F[k])=v by simp [v]) hF H p τ M
    hH hS hLocal A U e hA hInv (fun V hv ↦ (hTrace V hv).trans_eq (congrArg (S*·) hκ)) ω
  have hκ' : (Real.sqrt (((n+1:ℕ):ℝ)*ginibreComplexFrobeniusSq M))^2=κ₂ := by
    rw [← hκ]
    exact Real.sq_sqrt (mul_nonneg (by positivity) (ginibreComplexFrobeniusSq_nonneg M))
  rw [mul_pow,hκ'] at h
  exact h.trans_eq (by congr 2; ring)

theorem exists_norm_det_ginibreRingResidual_circle_le_linear_reserve (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ}, 3 ≤ n+1 → b ≤ n+1 →
      ∀ (x : U[n,k]) (Q : Matrix (Fin (n+1)×F[k]) (F[k]) ℂ) (T Z : M[k]) (ε : ℝ)
      (A : Matrix (I[n,k]⊕I[n,k]) (I[n,k]⊕I[n,k]) ℂ)
      (U : ComplexUnitary (I[n,k]⊕I[n,k])) (e : F⊕J≃I[n,k]⊕I[n,k]),
      x∈ginibreFrameClippingBox β → IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*R)
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε) := by
  obtain ⟨b, hb, K, hK, hBound⟩ := exists_norm_det_ginibreSparseRingResidual_circle_le_linear_reserve
    k hβ hτ hC hθ f
  refine ⟨b, hb, K, hK, ?_⟩
  intro F J _ _ _ _ _ hF n hL hbL x Q T Z ε A U e hx hA hInv hCol hRow g R E j ω
  have h := hBound hF hbL x (ginibreRingResidualBySite Q T Z ε) A U e
    (card_ginibreRingResidualBySite_row_support_le hL Q T Z ε) hx hA hInv hCol hRow ω
  simpa only [ginibreRingResidualScaleSq, ginibreComplexFrobeniusSq_eq_trace_re, Nat.cast_succ] using h

end NHBandPoisson
