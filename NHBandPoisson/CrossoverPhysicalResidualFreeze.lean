module

public import NHBandPoisson.CrossoverRingFrozenInverse
public import NHBandPoisson.CrossoverSparseCompressionFreeze
public import NHBandPoisson.CrossoverPhysicalResidualCircle

/-! On bounded transfer and Schur-energy sets the exact physical
compression can be evaluated with a flat inverse in the original
unitary gauge. The extensive background determinant remains separate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin k
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => (F[k]×F[k])
local notation "K[" k "," l "]" => P[k]×Fin l
local notation "A[" k "," l "]" => K[k,l]⊕P[k]
local notation "I[" k "," l "]" => J[l]×P[k]
local notation "U[" k "]" => ComplexUnitary (F[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

set_option maxHeartbeats 6500000 in
theorem exists_norm_ginibrePhysicalResidual_normalized_freezing (k : ℕ)
    {δ B P₀ : ℝ} (hδ : 0<δ) (hB : 0≤B) (hP₀ : 0≤P₀) :
    ∃ C ≥ (0:ℝ), ∀ η>0, ∃ d>0, ∀ {l : ℕ},3≤l+1 →
    ∀ (x : X[k,l]) (a : ℂ) (z : F[k+1]→ℂ), δ≤1-‖a‖^2 →
    (∀ i,‖z i‖≤1 ∧ ‖z i-a‖≤d) →
    ∀ (S : J[l]→M[k+1]) (U : J[l]→U[k+1]),
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i,‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
    (∀ i,‖((U i)⁻¹*U (finRotate (l+1) i)).val-1‖≤d) →
    ∀ (T Z : M[k+1]) (ε : ℝ) (Q Y : Matrix A[k+1,l] K[k+1,l] ℂ) (W : Matrix P[k+1] P[k+1] ℂ),
    let H := ginibreFrameTensorPhysicalPrefix x
    let H₀ := ginibreCycleFrameAdjoint l H
    let v : Matrix A[k+1,l] P[k+1] ℂ := ginibreCycleNormalColumns l
    Matrix.fromCols Q (H₀*v)∈Matrix.unitaryGroup A[k+1,l] ℂ →
    Matrix.fromCols Y (H₀⁻¹ᴴ*v*W)∈Matrix.unitaryGroup A[k+1,l] ℂ →
    let e := ginibreCycleModeToRingIndex l P[k+1]
    let R (i : J[l]) := S i-ginibreRingRadialShift z U i
    let B₀ := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let D := H₀*ginibreFlavoredCycleDifference l*H₀⁻¹
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let M := ginibreRingResidualBySite V T Z ε
    let G := ginibreRingUngaugedAugmented g h R U a
    let G₀ := crossoverRingUngaugeAugmented U (ginibreRingGaugedAugmentedFlat l (k+1) a)
    let f (i : J[l]) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let V₀ := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)
    let E := ginibreResidualOffDiagonal (M*V₀)
    let ep := (ginibrePairedComplementOrder K[k+1,l] P[k+1]).trans (Equiv.sumCongr e e)
    (∀ i j,‖V₀ i j‖≤B) → ginibreRingResidualScaleSq V T Z ε≤P₀ →
    ∃ C₀ : ComplexUnitary (I[k+1,l]⊕I[k+1,l]),
      let F₀ := ((C₀.valᴴ*(G₀+E)*C₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det/G₀.det
      ‖(ginibreSpecialGradeSite B₀ Θ Λ D (M.submatrix e e) a 1 Q).det/G.det-
        (‖(Yᴴ*D*Q).det‖^2:ℝ) • F₀‖≤‖(Yᴴ*D*Q).det‖^2*(C*η) := by
  obtain ⟨C₁,hC₁,Hinv⟩ := exists_crossoverRingUngaugedAugmented_inverse_freezing (k+1) (Nat.succ_pos k) hδ
  let s := 3*(k+1)*(k+1)
  let P := 2*Real.sqrt (((k+1:ℝ)*(k+1:ℝ))*(s:ℝ)*B^2*P₀)
  let m := (Fintype.card (P[k+1]⊕P[k+1]):ℝ)
  let H := (2+C₁^2)*m+C₁^2*P^2
  let C := Real.exp (C₁*P+4*H+1)*Real.sqrt (m+P^2)+(2*Real.exp (C₁*P+H/2))*P
  have hP : 0≤P := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
  have hC : 0≤C := add_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg two_pos.le (Real.exp_nonneg _)) hP)
  refine ⟨C,hC,?_⟩
  intro η hη
  let w := min η (1+P)⁻¹
  have hw : 0<w := lt_min hη (inv_pos.mpr (by positivity))
  have hwp : w*P≤1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hP).trans ?_
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0<1+P)).mpr (le_add_of_nonneg_left zero_le_one)
  obtain ⟨r,hr,hGauge⟩ := Hinv w hw
  obtain ⟨d,hd,hdR,hChart⟩ := exists_ginibreRingRadial_normalForm_chart (k+1) (Nat.succ_pos k) hr
  refine ⟨d,hd,?_⟩
  intro l hL x a z ha hz S U g h hFields hAngles T Z ε Q Y W Pfx H₀ v hQ hY e R B₀ Θ Λ D V M G G₀ f V₀ E ep hV₀ hEnergy
  have ha₁ : ‖a‖≤1 := by nlinarith only [hδ,ha,norm_nonneg a,sq_nonneg (‖a‖-1)]
  obtain ⟨_,hRad,hAngles'⟩ := hChart l hL a ha₁ z S U hz (fun i ↦ (hFields i).2.2) hAngles
  obtain ⟨hG,hG₀,hRows,hCols,_,hDiffR,hDiffC⟩ := hGauge l a ha g h R U
    (fun i ↦ (hFields i).1.trans hdR) (fun i ↦ (hFields i).2.1.trans hdR) hRad hAngles'
  obtain ⟨U₀,hEq⟩ := exists_ginibrePhysicalResidual_edge_minor hL x R U a T Z ε Q Y W hQ hY
  refine ⟨U₀,?_⟩
  have hSparse := card_ginibreRingResidualBySite_row_support_le hL V T Z ε
  have hScale : 4*(Fintype.card I[k+1,l]:ℝ)*(s:ℝ)*B^2*(Mᴴ*M).trace.re≤P^2 := by
    have hCard : (Fintype.card I[k+1,l]:ℝ)=(l+1:ℝ)*((k+1:ℝ)*(k+1:ℝ)) := by
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ]
    rw [hCard]
    have h' : P^2=4*(((k+1:ℝ)*(k+1:ℝ))*(s:ℝ)*B^2*P₀) := by
      unfold P
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [h']
    change (l+1:ℝ)*(Mᴴ*M).trace.re≤P₀ at hEnergy
    calc
      _ = (4*((k+1:ℝ)*(k+1:ℝ))*(s:ℝ)*B^2)*((l+1:ℝ)*(Mᴴ*M).trace.re) := by ring
      _ ≤ (4*((k+1:ℝ)*(k+1:ℝ))*(s:ℝ)*B^2)*P₀ :=
        mul_le_mul_of_nonneg_left hEnergy (by positivity)
      _ = _ := by ring
  have h := norm_ginibreSparseCompressionRatio_sub_le G₀ G hG₀ hG U₀ ep M V₀ s hSparse
    hB hC₁.le hP hw.le hV₀ hScale (fun i ↦ (hRows i).2) (fun j ↦ (hCols j).2)
      (fun i ↦ (hRows i).1) (fun j ↦ (hCols j).1) hDiffR hDiffC hwp
  let minor (A : Matrix (I[k+1,l]⊕I[k+1,l]) (I[k+1,l]⊕I[k+1,l]) ℂ) :=
    ((U₀.valᴴ*(A+E)*U₀.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det/A.det
  have hBound : ‖minor G-minor G₀‖≤C*η :=
    (show ‖minor G-minor G₀‖≤w*C from h).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hC).trans_eq (mul_comm _ _))
  have hExact := hEq 1
  change (ginibreSpecialGradeSite B₀ Θ Λ D (M.submatrix e e) a 1 Q).det=
    (‖(Yᴴ*D*Q).det‖^2:ℝ) • ((U₀.valᴴ*(G+(1:ℂ) • E)*U₀.val).submatrix
      (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det at hExact
  dsimp only
  rw [hExact,one_smul,smul_div_assoc,← smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hBound (sq_nonneg _)

end NHBandPoisson
