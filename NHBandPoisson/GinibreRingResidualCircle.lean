module

public import NHBandPoisson.GinibreRingResidualTransfers
public import NHBandPoisson.GinibreCompressionReindex

/-! The reset estimates for the actual residual give a circle bound
in the original site-edge coordinates from the localized ambient inverse. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "Sites[" L "," r "]" => (Fin L × (Fin r × Fin r))
local notation "Indices[" L "," r "]" => (Sites[L,r] ⊕ Sites[L,r])

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]

set_option maxHeartbeats 1200000 in
private theorem exists_norm_det_ginibreCompression_circle_of_transfer_bounds
    {c B C d : ℝ} (hc : 1≤c) (hB : 1≤B) (hC : 0≤C) (hd₀ : 0≤d) (r : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (A E₀ Δ : Matrix I I ℂ) (U : ComplexUnitary I) (e : F⊕J ≃ I) (ω : ℂ)
      (l : ℕ) (_hL : 1≤l) (κ₂ : ℝ) (_hκ₂ : 0≤κ₂),
      IsUnit A.det → ‖A⁻¹‖≤C →
      ginibreComplexFrobeniusSq E₀≤2*d*B^2*κ₂ →
      ‖(A⁻¹*E₀).trace‖≤2*Real.sqrt (d*B^2*C^2*κ₂) →
      ginibreComplexFrobeniusSq Δ≤2*d*((c*B)^l)^2*κ₂ →
      Δ.rank≤r*l →
      ‖((U.valᴴ*(A+ω • (E₀+Δ))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖≤
        ‖A.det‖*Real.exp (D*(1+(l:ℝ)^2+‖ω‖^2*κ₂)) := by
  let b := c*B
  let s := 2*d+1
  let K := (1+C)*((1+B)*(c*s))
  let P := (2+K^2)*(Fintype.card F:ℝ)+K^4+K+1
  let D := 4*P+(8+Real.log P)*r
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hd := hd₀
  have hs : 1 ≤ s := by unfold s; linarith
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hk := hc
  have hK : 1 ≤ K := by
    unfold K
    have hC₁ : 1 ≤ 1+C := by linarith
    have hB₁ : 1 ≤ 1+B := by linarith
    simpa only [one_mul] using
      mul_le_mul hC₁ (mul_le_mul hB₁ (mul_le_mul hk hs (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hP : 1 ≤ P := by unfold P; linarith only [hK₀,
    show 0 ≤ (2+K^2)*(Fintype.card F:ℝ) by positivity,show 0 ≤ K^4 by positivity]
  have hD : 0 ≤ D := by
    unfold D
    have hLog := Real.log_nonneg hP
    positivity
  have hKc : C ≤ K := by
    unfold K
    have hh : 1 ≤ (1+B)*(c*s) := by
      have hB₁ : 1 ≤ 1+B := by linarith
      simpa only [one_mul] using mul_le_mul hB₁ (mul_le_mul hk hs (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hC' : C ≤ 1+C := le_add_of_nonneg_left zero_le_one
    simpa only [mul_one] using mul_le_mul hC' hh zero_le_one (add_nonneg zero_le_one hC)
  have hKb : s*b ≤ K := by
    have hB' : B ≤ 1+B := le_add_of_nonneg_left zero_le_one
    have hbs : B*(c*s) ≤ (1+B)*(c*s) :=
      mul_le_mul_of_nonneg_right hB' (mul_nonneg (zero_le_one.trans hk) hs₀)
    calc
      _ = 1*(B*(c*s)) := by rw [one_mul]; unfold b; ac_rfl
      _ ≤ K := mul_le_mul (le_add_of_nonneg_right hC) hbs
        (mul_nonneg hB₀ (mul_nonneg (zero_le_one.trans hk) hs₀)) (add_nonneg zero_le_one hC)
  have hKtr : s*B*C ≤ K := by
    have hbs : B*(1*s) ≤ (1+B)*(c*s) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (mul_le_mul_of_nonneg_right hk hs₀)
        (mul_nonneg zero_le_one hs₀) (add_nonneg zero_le_one hB₀)
    calc
      _ = C*(B*(1*s)) := by rw [one_mul]; ac_rfl
      _ ≤ K := mul_le_mul (le_add_of_nonneg_left zero_le_one) hbs
        (mul_nonneg hB₀ (mul_nonneg zero_le_one hs₀)) (add_nonneg zero_le_one hC)
  have hKloc : s*B ≤ K := by
    refine (show s*B ≤ s*b from ?_).trans hKb
    unfold b
    simpa only [one_mul] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hB₀) hs₀
  have hsd : 4*d ≤ s^2 := by unfold s; nlinarith only [sq_nonneg d]
  have hsd' : 2*d ≤ s^2 := by linarith
  refine ⟨D,hD,?_⟩
  intro I J _ _ _ _ A E₀ Δ U e ω l hl κ₂ hκ₂ hA hInv hHS hT hReset hRank
  let κ := Real.sqrt κ₂
  have hκ : 0≤κ := Real.sqrt_nonneg _
  have hκSq : κ^2=κ₂ := Real.sq_sqrt hκ₂
  have hT' : ‖(A⁻¹*E₀).trace‖ ≤ K*κ := by
    refine hT.trans ?_
    refine (show 2*Real.sqrt (d*B^2*C^2*κ₂) ≤ (s*B*C)*κ from ?_).trans
      (mul_le_mul_of_nonneg_right hKtr hκ)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),← hκSq]
    calc
      _ = (4*d)*(B*C*κ)^2 := by
        rw [mul_pow (B*C),mul_pow B]
        ring
      _ ≤ s^2*(B*C*κ)^2 := mul_le_mul_of_nonneg_right hsd (sq_nonneg _)
      _ = _ := by
        rw [mul_pow (s*B*C),mul_pow (s*B),mul_pow s,mul_pow (B*C),mul_pow B]
        ring
  have hHS' : ginibreComplexFrobeniusSq E₀ ≤ (K*κ)^2 := by
    refine hHS.trans ?_
    calc
      _ = (2*d)*(B*κ)^2 := by
        rw [← hκSq]
        rw [mul_pow B]
        ring
      _ ≤ s^2*(B*κ)^2 := mul_le_mul_of_nonneg_right hsd' (sq_nonneg _)
      _ = ((s*B)*κ)^2 := by
        rw [mul_pow (s*B),mul_pow s,mul_pow B]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKloc hκ) _
  have hp : s*b^l ≤ K^l := by
    calc
      _ ≤ s^l*b^l := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hs hl)
        (by positivity)
      _ = (s*b)^l := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hKb _
  have hReset' : ginibreComplexFrobeniusSq Δ ≤ (K^l*κ)^2 := by
    refine hReset.trans ?_
    calc
      _ = (2*d)*(b^l*κ)^2 := by
        change 2*d*(b^l)^2*κ₂=_
        rw [← hκSq]
        rw [mul_pow (b^l)]
        ring
      _ ≤ s^2*(b^l*κ)^2 := mul_le_mul_of_nonneg_right hsd' (sq_nonneg _)
      _ = ((s*b^l)*κ)^2 := by
        rw [mul_pow (s*b^l),mul_pow s,mul_pow (b^l)]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp hκ) _
  have h := norm_det_ginibreCompression_circle_le A E₀ Δ U e ω hA r hl hK hκ
    (hInv.trans hKc) hT' hHS' hRank hReset'
  have hw : (‖ω‖*κ)^2=‖ω‖^2*κ₂ := by rw [mul_pow,hκSq]
  simpa only [hw] using h

set_option maxHeartbeats 1600000 in
theorem exists_norm_det_ginibreRingResidual_circle_le_uniform (k : ℕ) {δ τ C : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J], ∀ {n : ℕ} (_hL : 3 ≤ n+1)
      (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1))
      (Q : Matrix (Fin (n+1) × Fin (k+1)) (Fin (k+1)) ℂ)
      (T Z : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (ε : ℝ)
      (A : Matrix (Indices[n+1,k+1]) (Indices[n+1,k+1]) ℂ)
      (U : ComplexUnitary (Indices[n+1,k+1])) (e : F ⊕ J ≃ Indices[n+1,k+1]),
      x ∈ ginibreFrameClippingBox δ →
      IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*R)
      let l := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ,
        ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
          ‖A.det‖*Real.exp (D*(1+(l:ℝ)^2+‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε)) := by
  obtain ⟨B,hB,hBound⟩ := exists_ginibreRingResidualTransfer_bounds k hδ hτ
  let d : ℝ := ((k+1:ℝ)*(k+1:ℝ))*(3*((k+1:ℝ)*(k+1:ℝ)))
  have hK : (1:ℝ)≤k+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨D,hD,Hdet⟩ := exists_norm_det_ginibreCompression_circle_of_transfer_bounds
    (F:=F) hK hB hC (by positivity : 0≤d) (2*((k+1)*(k+1)))
  refine ⟨D,hD,?_⟩
  intro J _ _ n hL x Q T Z ε A U e hx hA hInv hCol hRow g R E l ω
  let f := ginibreFrameTangentIntervalTransferLog x
  let H := ginibreTensorTransferPrefix g
  let R₀ := ginibreResetVolterraMatrix H (ginibreGreedySiteInterval f τ) (fun q ↦ q.val.val.1.val)
  let M := ginibreRingResidualBySite Q T Z ε
  let E₀ := ginibreResidualOffDiagonal (M*R₀)
  let Δ := ginibreResidualOffDiagonal (M*(R-R₀))
  let κ₂ := ginibreRingResidualScaleSq Q T Z ε
  have hκ₂ : 0≤κ₂ := ginibreRingResidualScaleSq_nonneg Q T Z ε
  have hl : 1≤l := by
    let q := ginibreGreedySiteInterval f τ (0 : Fin (n+1))
    exact Finset.card_pos.mpr ⟨q.val,q.property⟩
  have hE : E₀+Δ=E := by
    change ginibreResidualOffDiagonal (M*R₀)+ginibreResidualOffDiagonal (M*(R-R₀))=
      ginibreResidualOffDiagonal (M*R)
    rw [← ginibreResidualOffDiagonal_add,← Matrix.mul_add,
      show R₀+(R-R₀)=R by abel]
  obtain ⟨hHS,hT,hReset,hRank⟩ := hBound hL x Q T Z ε A⁻¹ hC hx hCol hRow
  rw [← hE]
  exact Hdet A E₀ Δ U e ω l hl κ₂ hκ₂ hA hInv hHS hT hReset hRank

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exists_norm_det_ginibreRingResidual_circle_le (k : ℕ) {δ τ C : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} (_hL : 3 ≤ n+1)
      (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1))
      (Q : Matrix (Fin (n+1) × Fin (k+1)) (Fin (k+1)) ℂ)
      (T Z : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (ε : ℝ)
      (A : Matrix (Indices[n+1,k+1]) (Indices[n+1,k+1]) ℂ)
      (U : ComplexUnitary (Indices[n+1,k+1])) (e : F ⊕ J ≃ Indices[n+1,k+1]),
      x ∈ ginibreFrameClippingBox δ →
      IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₂₁ i j‖) ≤ C) →
      (∀ j, (∑ i, ‖A⁻¹.toBlocks₁₂ j i‖) ≤ C) →
      let g (i : Fin (n+1)) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
      let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix g)
      let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*R)
      let l := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∀ ω : ℂ,
        ‖((U.valᴴ*(A+ω • E)*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
          ‖A.det‖*Real.exp (D*(1+(l:ℝ)^2+‖ω‖^2*ginibreRingResidualScaleSq Q T Z ε)) := by
  obtain ⟨D,hD,H⟩ := exists_norm_det_ginibreRingResidual_circle_le_uniform (F:=F) k hδ hτ hC
  exact ⟨D,hD,H (J:=J)⟩

end NHBandPoisson
