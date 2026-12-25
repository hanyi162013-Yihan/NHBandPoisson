module

public import NHBandPoisson.CrossoverPositiveDefectVolterraTransfer

/-! The physical sparse residual admits the Volterra Gaussian reserve
with positive defects included through the scaled recurrence. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "I[" n "," k "]" => (Fin (n+1) × (Fin (k+1) × Fin (k+1)))
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "U[" n "," k "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

set_option maxHeartbeats 3000000 in
theorem exists_norm_det_ginibreSparseRingResidual_circle_le_positive_defects (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ}, b ≤ n+1 →
      ∀ (x : U[n,k]) (M : Matrix I[n,k] I[n,k] ℂ)
      (A : Matrix (I[n,k]⊕I[n,k]) (I[n,k]⊕I[n,k]) ℂ)
      (U : ComplexUnitary (I[n,k]⊕I[n,k])) (e : F⊕J≃I[n,k]⊕I[n,k])
      (D : Finset (Fin (n+1))),
      (∀ i, ((Finset.univ : Finset I[n,k]).filter (fun j ↦ M i j ≠ 0)).card ≤ 3*(k+1)*(k+1)) →
      (∀ i ∉ D, ∀ j, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) j| ≤ β) →
      IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)
      let E := ginibreResidualOffDiagonal (M*R)
      let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) D
      let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
      let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
        schurScalarCoercivityConstant)
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (K*(1+(j:ℝ)+D.card)+
          θ*‖ω‖^2*((n+1:ℝ)*ginibreComplexFrobeniusSq M)+(k+1:ℝ)^2*c) := by
  obtain ⟨B,hB,hVol⟩ := exists_norm_ginibreVolterraSiteTransfer_clipped_le k hβ hτ
  let v := (k+1)*(k+1)
  let s := 3*v
  let d := (s:ℝ)*(v:ℝ)
  let S := 2*Real.sqrt (d*B^2*C^2)
  obtain ⟨b,hb,K,hK,hEst⟩ :=
    exists_norm_det_ginibreVolterraCompression_le_defect_linear_reserve
      (C:=C) (S:=S) f s v hB.le hθ
  refine ⟨b,hb,K+(v:ℝ),add_nonneg hK (Nat.cast_nonneg _),?_⟩
  intro F J _ _ _ _ _ hF n hbL x M A U e D hSparse hx hA hInv hCol hRow g R E g₀ j c ω
  let H := ginibreTensorTransferPrefix g
  let H₀ := ginibreTensorTransferPrefix g₀
  let T := crossoverPositiveDefectEndpoints D
  let p := ginibreFrameIntervalTransferLog g₀
  let κ₂ := (n+1:ℝ)*ginibreComplexFrobeniusSq M
  let κ := Real.sqrt κ₂
  have hLocal : ∀ t∈ginibreGreedyIntervalPartition p τ, ∀ {a b : Fin (n+1)},
      t.val.1.val ≤ a.val → a ≤ b → b.val ≤ t.val.2.val →
      ‖ginibreVolterraSiteTransfer H₀ b a‖ ≤ B :=
    hVol (ginibreFrameClosedTangentField x) D hx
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
  have hv : Fintype.card (F[k]×F[k])=v := by simp [v]
  have h := hEst hbL hv hF H H₀ T p τ M
    (isUnit_det_ginibreTensorTransferPrefix g) (isUnit_det_ginibreTensorTransferPrefix g₀)
    (fun q hq => ginibreVolterraSiteTransfer_eq_clipped_outside_defectEndpoints
      (ginibreFrameClosedTangentField x) D q hq)
    hS hLocal A U e hA hInv (fun V hv ↦ (hTrace V hv).trans_eq (congrArg (S*·) hκ)) ω
  have hκ' : (Real.sqrt (((n+1:ℕ):ℝ)*ginibreComplexFrobeniusSq M))^2=κ₂ := by
    rw [← hκ]
    exact Real.sq_sqrt (mul_nonneg (by positivity) (ginibreComplexFrobeniusSq_nonneg M))
  dsimp only at h
  rw [mul_pow,hκ'] at h
  let z := ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖
  have hc := le_prod_crossoverPositiveDefectVolterraScale_sq (ginibreFrameClosedTangentField x) D
  dsimp only at hc
  rw [hv] at hc
  have hScale := (mul_le_mul_of_nonneg_right hc (norm_nonneg _ : 0 ≤ z)).trans h
  have hCardT : (T.card:ℝ) ≤ D.card := by exact_mod_cast card_crossoverPositiveDefectEndpoints_le D
  have hCardS : ((Finset.univ.filter (fun i : I[n,k] => crossoverVolterraDefectScale H T i.1 ≠ 1)).card:ℝ)
      ≤ (T.card:ℝ)*(v:ℝ) := by
    have hn := card_crossoverVolterraDefectScale_ne_one_le H T
    rw [hv] at hn
    exact_mod_cast hn
  have hKBound : K*(1+(j:ℝ)+(T.card:ℝ))+(T.card:ℝ)*(v:ℝ) ≤
      (K+(v:ℝ))*(1+(j:ℝ)+D.card) := by
    have h₁ := mul_le_mul_of_nonneg_left hCardT hK
    have h₂ := mul_le_mul_of_nonneg_right hCardT (Nat.cast_nonneg v)
    nlinarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) v,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) (Nat.cast_nonneg (α:=ℝ) j)]
  have hExponent :
      K*(1+((j+T.card:ℕ):ℝ))+θ*‖ω‖^2*κ₂+
        ((Finset.univ.filter (fun i : I[n,k] => crossoverVolterraDefectScale H T i.1 ≠ 1)).card:ℝ) ≤
        (K+(v:ℝ))*(1+(j:ℝ)+D.card)+θ*‖ω‖^2*κ₂ := by
    rw [Nat.cast_add]
    linarith only [hCardS,hKBound]
  have hScale' : Real.exp (-(v:ℝ)*c)*z ≤
      ‖A.det‖*Real.exp ((K+(v:ℝ))*(1+(j:ℝ)+D.card)+θ*‖ω‖^2*κ₂) :=
    hScale.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [← mul_assoc] using hExponent)) (norm_nonneg _))
  have hFinal : z ≤ (‖A.det‖*Real.exp ((K+(v:ℝ))*(1+(j:ℝ)+D.card)+θ*‖ω‖^2*κ₂)) /
      Real.exp (-(v:ℝ)*c) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm z] using hScale')
  rw [div_eq_mul_inv,← Real.exp_neg, mul_assoc,← Real.exp_add] at hFinal
  refine hFinal.trans_eq ?_
  congr 2
  unfold v
  push_cast
  ring

end NHBandPoisson
