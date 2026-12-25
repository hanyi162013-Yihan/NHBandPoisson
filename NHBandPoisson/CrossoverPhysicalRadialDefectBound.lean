module

public import NHBandPoisson.CrossoverWishartRadialDefectRows
public import NHBandPoisson.CrossoverNormalizedPhysicalGrade

/-! The special determinant at an arbitrary Wishart field is controlled
by the background with the exceptional radii replaced by identity.
The Schur energy retains its arbitrarily small growth coefficient. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

set_option maxHeartbeats 6800000 in
theorem exists_norm_det_ginibrePhysicalGradeSite_le_with_radialDefects (k : ℕ)
    {δ β τ θ : ℝ} (hδ : 0<δ) (hβ : 0≤β) (hτ : 0≤τ) (hθ : 0<θ) :
    ∃ b : ℕ,0<b ∧ ∃ d K C : ℝ,0<d ∧ 0≤K ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 → b≤l+1 →
    ∀ (x : X[k,l]), x∈ginibreFrameClippingBox β →
    ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k]→ℂ, (∀ j,‖z j‖≤1 ∧ ‖z j-a‖≤d) →
    ∀ (S : J[l]→M[k]) (Y : J[l]→ComplexUnitary (F[k])),
    ∀ rₛ : ℝ,0≤rₛ → rₛ≤d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i,‖g i-1‖≤d ∧ ‖h i-1‖≤d) →
    (∀ i,‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
    ∀ (M₁ : Matrix (J[l] × (F[k] × F[k])) (J[l] × (F[k] × F[k])) ℂ)
      (T₀ : Matrix (F[k] × F[k]) (F[k] × F[k]) ℂ),
    (∀ i, ((Finset.univ : Finset (J[l] × (F[k] × F[k]))).filter (fun j => M₁ i j ≠ 0)).card ≤
      3 * (k + 1) * (k + 1)) →
    let e := ginibreCycleModeToRingIndex l (F[k] × F[k])
    let S₀ := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    let N₀ := S₀ * ginibreCycleNormalColumns l
    (M₁.submatrix e e) * N₀ = N₀ * T₀ →
    let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
    let R' (i : J[l]) := crossoverWishartRadiusClip rₛ S i-ginibreRingRadialShift z Y i
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
    let G' := ginibreRingGaugedAugmented g h R' Y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let b₀ := (2+4*C*(k+1:ℝ)^4)*(1+(l+1:ℝ))^2
    let P := ∏ i∈crossoverWishartRadiusDefectSites rₛ S,(b₀*(1+‖S i‖))^((k+1)*(k+1))
    let B₀ := (ginibreRingFlavorDiagonal (fun i => R i * (Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let D₀ := S₀ * ginibreFlavoredCycleDifference l * S₀⁻¹
    ∃ Q : Matrix (((F[k] × F[k]) × Fin l) ⊕ (F[k] × F[k])) ((F[k] × F[k]) × Fin l) ℂ,
      Matrix.fromCols Q N₀ ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖(ginibreSpecialGradeSite B₀ Θ Λ D₀ (M₁.submatrix e e) a 1 Q).det / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G'.det/G₀.det‖*
        Real.exp (K*(1+(j:ℝ))+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))*P := by
  obtain ⟨C,hC,Hinv⟩ := exists_crossoverRingUngaugedAugmented_inverse_freezing (k+1) (Nat.succ_pos k) hδ
  obtain ⟨t,ht,Hchart⟩ := Hinv 1 zero_lt_one
  obtain ⟨d,hd,hdt,Hrad⟩ := exists_ginibreRingRadial_normalForm_chart (k+1) (Nat.succ_pos k) ht
  let F₀ := (F[k]×F[k])⊕(F[k]×F[k])
  obtain ⟨b,hb,K,hK,Hcircle⟩ :=
    exists_norm_det_ginibreSparseRingResidual_defectRows_le k hβ hτ hC hθ (Fintype.card F₀)
  refine ⟨b,hb,d,K,C,hd,hK,hC,?_⟩
  intro l hL hbL x hx a ha z hz S Y rₛ hrₛ hrd g h hFields hAngles M₁ T₀ hSparse e S₀ N₀ hM R R' Δ G' G₀ j b₀ P B₀ Θ Λ D₀
  have ha₁ : ‖a‖≤1 := by nlinarith only [hδ,ha,norm_nonneg a,sq_nonneg (‖a‖-1)]
  obtain ⟨_,hRad,hRel⟩ := Hrad l hL a ha₁ z (crossoverWishartRadiusClip rₛ S) Y hz
    (fun i ↦ (norm_crossoverWishartRadiusClip_sub_one_le hrₛ S i).trans hrd) hAngles
  obtain ⟨hInv,_,hRows,hCols,_,_,_⟩ := Hchart l a ha g h R' Y
    (fun i ↦ (hFields i).1.trans hdt) (fun i ↦ (hFields i).2.trans hdt) hRad hRel
  let A := ginibreRingUngaugedAugmented g h R' Y a
  let B := ginibreRingUngaugedAugmented g h R Y a
  let D := B-A
  let F := crossoverWishartRadiusDefectRows rₛ S
  let Q₀ := ginibreFrameTensorPhysicalPrefix x
  obtain ⟨Q,Q',W,hQ,hQ'⟩ := exists_ginibreCyclePairedNormalFrames l Q₀
    (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x)
  let ep := (ginibrePairedComplementOrder ((F[k]×F[k])×Fin l) (F[k]×F[k])).trans (Equiv.sumCongr e e)
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨C₀,hEq⟩ := exists_ginibrePhysicalSource_edge_minor hL x R Y a M₁ T₀ Q Q' W hQ hQ' hM
  let f (i : J[l]) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
  let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
  let J₀ := ‖(Q'ᴴ*D₀*Q).det‖^2
  let L := Real.exp (K*(1+(j:ℝ))+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))
  have hD : ∀ i∉F,∀ j,D i j=0 := crossoverWishartRadius_ungauged_defectRow_support
    g h S (ginibreRingRadialShift z Y) Y a rₛ
  have hMinor := Hcircle rfl hbL x M₁ A D F C₀ ep hSparse hx hInv (fun i ↦ (hRows i).1)
    (fun j ↦ (hCols j).1) hD 1
  have hA : A+D=B := by unfold D; abel
  rw [hA,one_smul,norm_one,one_pow,mul_one] at hMinor
  have hPol := crossoverWishartRadius_ungauged_defectPoleProduct_le (Nat.succ_pos k)
    g h S (ginibreRingRadialShift z Y) Y a rₛ hC
  dsimp only at hPol
  simp only [Nat.cast_succ] at hPol
  change 2^F.card*(∏ i∈F, (1+(crossoverDefectRowRadius C F D i)⁻¹))≤P at hPol
  have hNorm :
      ‖((C₀.valᴴ*(B+E)*C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det‖≤‖A.det‖*L*P := by
    refine hMinor.trans ?_
    have hP' := mul_le_mul_of_nonneg_left hPol
      (show 0≤‖A.det‖*L from mul_nonneg (norm_nonneg A.det) (Real.exp_nonneg _))
    convert hP' using 1
    ring
  have hExact := hEq 1
  change (ginibreSpecialGradeSite _ _ _ D₀ (M₁.submatrix e e) a 1 Q).det=
    (J₀:ℝ) • ((C₀.valᴴ*(B+(1:ℂ) • E)*C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det at hExact
  have hPref := ginibrePhysicalResidual_circle_prefactor_le hδ a ha x R' Y Q Q' W hQ hQ'
  have hAG : A.det=G'.det := (det_ginibreRingGaugedAugmented_eq_ungauged g h R' Y a).symm
  have hP₀ : 0≤P := Finset.prod_nonneg (fun _ _ ↦ by unfold b₀; positivity)
  change J₀*‖G'.det‖/‖Δ‖≤‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G'.det/G₀.det‖ at hPref
  rw [hExact,one_smul,norm_div,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  change (J₀*‖((C₀.valᴴ*(B+E)*C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det‖)/‖Δ‖≤_
  calc
    _ ≤ (J₀*(‖A.det‖*L*P))/‖Δ‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (sq_nonneg _)) (norm_nonneg _)
    _ = (J₀*‖G'.det‖/‖Δ‖)*L*P := by rw [hAG]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPref (Real.exp_nonneg _)) hP₀

set_option maxHeartbeats 6800000 in
theorem exists_norm_ginibrePhysicalSpecialRadialFactor_le_with_radialDefects (k : ℕ)
    {δ β τ θ : ℝ} (hδ : 0<δ) (hβ : 0≤β) (hτ : 0≤τ) (hθ : 0<θ) :
    ∃ b : ℕ,0<b ∧ ∃ d K C : ℝ,0<d ∧ 0≤K ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 → b≤l+1 →
    ∀ (x : X[k,l]), x∈ginibreFrameClippingBox β →
    ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k]→ℂ, (∀ j,‖z j‖≤1 ∧ ‖z j-a‖≤d) →
    ∀ (S : J[l]→M[k]) (Y : J[l]→ComplexUnitary (F[k])),
    ∀ rₛ : ℝ,0≤rₛ → rₛ≤d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i,‖g i-1‖≤d ∧ ‖h i-1‖≤d) →
    (∀ i,‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
    ∀ (T Z : M[k]) (ε : ℝ), Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
    ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
    let V : V[k,l] := ginibreRingFrameNormalScale l •
      ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ=1 →
    let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
    let R' (i : J[l]) := crossoverWishartRadiusClip rₛ S i-ginibreRingRadialShift z Y i
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
    let G' := ginibreRingGaugedAugmented g h R' Y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let b₀ := (2+4*C*(k+1:ℝ)^4)*(1+(l+1:ℝ))^2
    let P := ∏ i∈crossoverWishartRadiusDefectSites rₛ S,(b₀*(1+‖S i‖))^((k+1)*(k+1))
    ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T) V U R Y/Δ‖≤
      ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G'.det/G₀.det‖*
        Real.exp (K*(1+(j:ℝ))+θ*ginibreRingResidualScaleSq V T Z ε)*P := by
  obtain ⟨b, hb, d, K, C, hd, hK, hC, hBound⟩ :=
    exists_norm_det_ginibrePhysicalGradeSite_le_with_radialDefects k hδ hβ hτ hθ
  refine ⟨b, hb, d, K, C, hd, hK, hC, ?_⟩
  intro l hL hbL x hx a ha z hz S Y rₛ hrₛ hrd g h hFields hAngles T Z ε hDiag U hU V hP R R' Δ G' G₀ j b₀ P
  let M₁ := ginibreRingResidualBySite V T Z ε
  let T₀ := (1 : M[k]) ⊗ₖ ((ε : ℂ) • Z) - T ⊗ₖ (1 : M[k])
  obtain ⟨Q, hQ, hGrade⟩ := hBound hL hbL x hx a ha z hz S Y rₛ hrₛ hrd hFields hAngles M₁ T₀
    (card_ginibreRingResidualBySite_row_support_le hL V T Z ε)
    (ginibrePhysicalFrame_residual_and_volterra_in_modes hL x T Z ε).1
  have hSite := det_ginibrePhysicalGradeSite_one_eq_specialRadialFactor hL a z x R Y T Z ε hDiag U hU hP Q hQ
  dsimp only at hSite hGrade
  rw [ginibreRingFlavoredFrameDifference_in_modes (ginibreFramePhysicalPrefix x)] at hSite
  simp only [R, M₁, V] at hSite hGrade
  erw [hSite, ginibreComplexFrobeniusSq_eq_trace_re] at hGrade
  exact hGrade

end NHBandPoisson
