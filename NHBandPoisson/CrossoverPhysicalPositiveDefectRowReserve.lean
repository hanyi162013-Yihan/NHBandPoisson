module

public import NHBandPoisson.CrossoverPhysicalPositiveDefectResidual
public import NHBandPoisson.CrossoverPhysicalDefectCompression

/-! Row interpolation applies to the compressed special determinant
with the scaled Volterra reserve at positive defects. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "I[" n "," k "]" => (Fin (n+1) × (Fin (k+1) × Fin (k+1)))
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" n "," k "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "Z[" n "," k "]" => (I[n,k]⊕I[n,k])
local notation "N[" n "," k "]" => Matrix (Z[n,k]) (Z[n,k]) ℂ

set_option maxHeartbeats 4000000 in
theorem exists_norm_det_ginibreSparseRingResidual_positive_defectRows_le (k : ℕ)
    {β τ C θ : ℝ} (hβ : 0≤β) (hτ : 0≤τ) (hC : 0<C) (hθ : 0<θ)
    (f : ℕ) :
    ∃ b : ℕ,0<b ∧ ∃ K : ℝ,0≤K ∧ ∀ {F J : Type*}
      [Fintype F] [DecidableEq F] [Nonempty F] [Fintype J] [DecidableEq J], Fintype.card F=f →
      ∀ {n : ℕ}, b≤n+1 →
      ∀ (x : X[n,k]) (M₁ : Matrix I[n,k] I[n,k] ℂ)
      (A D : N[n,k]) (S : Finset (Z[n,k])) (U : ComplexUnitary (Z[n,k])) (e : F⊕J≃Z[n,k])
      (T : Finset (Fin (n+1))),
      (∀ i, ((Finset.univ : Finset I[n,k]).filter (fun j ↦ M₁ i j ≠ 0)).card ≤ 3*(k+1)*(k+1)) →
      (∀ i ∉ T, ∀ j, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) j| ≤ β) →
      IsUnit A.det →
      (∀ i, (∑ j, ‖A⁻¹ i j‖)≤C) → (∀ j, (∑ i, ‖A⁻¹ i j‖)≤C) →
      (∀ i∉S,∀ j,D i j=0) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g))
      let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
      let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
      let c := ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
        schurScalarCoercivityConstant)
      ∀ ω : ℂ, ‖((U.valᴴ*(A+D+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤
        (2^S.card*‖A.det‖*Real.exp (K*(1+(j:ℝ)+T.card)+θ*‖ω‖^2*((n+1:ℝ)*ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c))*
          (∏ i∈S, (1+(crossoverDefectRowRadius C S D i)⁻¹)) := by
  obtain ⟨b,hb,K,hK,H⟩ := exists_norm_det_ginibreSparseRingResidual_circle_le_positive_defects
    k hβ hτ (C:=2*C) (mul_nonneg two_pos.le hC.le) hθ f
  refine ⟨b,hb,K,hK,?_⟩
  intro F J _ _ _ _ _ hf n hbN x M₁ A D S U e T hSparse hx hA hRow hCol hD g E g₀ j c ω
  apply norm_ginibreCompression_add_defectRows_le A D (ω • E) U e S hA hC (Real.exp_nonneg _) hRow hCol hD
  intro B hB hInv hRB hCB
  exact H hf hbN x M₁ B U e T hSparse hx hB hInv
    (fun j ↦ (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ norm_nonneg (B⁻¹ (.inl i) (.inl j)))).trans
      (by simpa only [Fintype.sum_sum_type,Matrix.toBlocks₂₁,Matrix.of_apply] using hCB (.inl j)))
    (fun i ↦ (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ norm_nonneg (B⁻¹ (.inl i) (.inl j)))).trans
      (by simpa only [Fintype.sum_sum_type,Matrix.toBlocks₁₂,Matrix.of_apply] using hRB (.inl i))) ω

end NHBandPoisson
