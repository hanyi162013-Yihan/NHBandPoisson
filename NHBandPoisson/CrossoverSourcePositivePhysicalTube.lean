module

public import NHBandPoisson.CrossoverSourcePositiveMassCross

/-! An anchored prefix tube and small local coordinates give uniform
inverse mass bounds and linear physical Gram differences. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 5400000 in
theorem exists_crossoverSourcePositive_physicalTube (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {l : ℕ} (u : U[k+1,l]),
      (∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B) → (∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B) →
      let e := finRotate (l+1)
      let s (i : Fin (l+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
      let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
      let S := frameMassThreePointAverage e F
      (∀ i, s i ≤ δ) →
      ∀ i, IsUnit (F i).det ∧ IsUnit (S i).det ∧ ‖(F i)⁻¹‖ ≤ C ∧ ‖(S i)⁻¹‖ ≤ C ∧
        ‖crossoverRingFrameDifference e F i‖ ≤ C*s i := by
  let H₀ := Real.sqrt (k+1:ℝ)*B^2
  let D := 5*H₀^2
  have hD : 0 < D := by unfold D H₀; positivity
  let C := max (2*B^4) D
  have hC : 0 < C := hD.trans_le (le_max_right _ _)
  let δ := min (1/160:ℝ) (1/(2*B^4*D))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro l u hG hGi e s F S hs i
  let G := ginibreFrameAnchoredPrefix u
  let H := ginibreFramePhysicalPrefix u
  let R := ginibreFrameMassRoot l G
  let f := ginibreFrameClosedTangentField u
  let v (j : Fin (l+1)) := ginibreFrameTriangular (f j)
  have hg (j : Fin (l+1)) : IsUnit (G j) := (ginibreFrameActualTangentPrefix u j).isUnit
  have hH (j : Fin (l+1)) : IsUnit (H j).det := ginibreFramePhysicalPrefix_isUnit_det u j
  have hNorm (j : Fin (l+1)) : ‖H j‖ ≤ H₀ := by
    change ‖R⁻¹*G j‖ ≤ H₀
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_ginibreSourcePositive_massRoot_inv_le u hGi)
      (hG j) (norm_nonneg _) (by positivity)).trans_eq (by unfold H₀; ring))
  have hInv (j : Fin (l+1)) : ‖(H j)⁻¹‖ ≤ B^2 := by
    change ‖(ginibreMassNormalizedFrame l G j)⁻¹‖ ≤ _
    rw [ginibreMassNormalizedFrame_inv l G hg j]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hGi j) (norm_ginibreFrameMassRoot_le l G hg hB.le hG)
      (norm_nonneg _) hB.le).trans_eq (by ring))
  have hF (j : Fin (l+1)) : IsUnit (F j).det := by
    change IsUnit ((H j)*(H j)ᴴ).det
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact (hH j).mul (hH j).star
  have hFi (j : Fin (l+1)) : ‖(F j)⁻¹‖ ≤ B^4 := by
    change ‖((H j)*(H j)ᴴ)⁻¹‖ ≤ _
    rw [Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul (hInv j) (hInv j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hV (j : Fin (l+1)) : ‖v j*(v j)ᴴ-1‖ ≤ 5*s j := by
    let y := hermitianMatrixOfCoordinates (f j)
    have hY : ‖y‖ ≤ s j := (Real.le_sqrt (norm_nonneg _) (ginibreComplexFrobeniusSq_nonneg _)).mpr
      (sq_norm_ginibreL2Operator_le_frobenius _)
    have hSize : s j ≤ 1/160 := (hs j).trans (min_le_left _ _)
    have h₀ : 0 ≤ s j := ginibreFrameCoordinateSize_nonneg _
    have hDiag (a : Fin (k+1)) : |(f j).1 a/2| ≤ s j := by
      have h := abs_ginibreHermitianTangentComponent_le_size (f j) (.inl a)
      change |(f j).1 a| ≤ s j at h
      rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      linarith only [h,h₀]
    have h := (ginibreFrameTriangular_gram_taylor (f j) h₀ (hSize.trans (by norm_num))
      (norm_ginibreFrameShear_le_size _) hDiag).1
    have hTriangle := norm_add_le (v j*(v j)ᴴ-1-y) y
    rw [sub_add_cancel] at hTriangle
    exact hTriangle.trans (by
      have h' := add_le_add h hY
      change ‖v j*(v j)ᴴ-1-y‖ + ‖y‖ ≤ 28*(s j)^2+s j at h'
      refine h'.trans ?_
      nlinarith only [h₀,mul_nonneg h₀ (show 0 ≤ 1/160-s j by linarith only [hSize])])
  have hStep (j : Fin (l+1)) : ‖crossoverRingFrameDifference e F j‖ ≤ D*s j := by
    have hRel : (H j)⁻¹*H (e j) = v j := (ginibreFramePhysicalPrefix_relative_fields u j).2
    have hJ : H (e j) = H j*v j := by
      rw [← hRel,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hH j),Matrix.one_mul]
    have hGram : crossoverRingFrameDifference e F j = H j*(v j*(v j)ᴴ-1)*(H j)ᴴ := by
      change H (e j)*(H (e j))ᴴ-H j*(H j)ᴴ = _
      rw [hJ,Matrix.conjTranspose_mul]
      noncomm_ring
    rw [hGram]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    have hA : ‖H j*(v j*(v j)ᴴ-1)‖ ≤ H₀*(5*s j) :=
      (norm_mul_le _ _).trans (mul_le_mul (hNorm j) (hV j) (norm_nonneg _) (by unfold H₀; positivity))
    calc
      _ ≤ (H₀*(5*s j))*H₀ := mul_le_mul hA (hNorm j) (norm_nonneg _)
        (mul_nonneg (by unfold H₀; positivity) (mul_nonneg (by norm_num) (ginibreFrameCoordinateSize_nonneg _)))
      _ = D*s j := by unfold D; ring
  have hClose : ‖S i-F i‖ ≤ D*δ := by
    have hEq : S i-F i = (1/3:ℂ) •
        (crossoverRingFrameDifference e F i-crossoverRingFrameDifference e F (e.symm i)) := by
      unfold S frameMassThreePointAverage crossoverRingFrameDifference
      simp only [Equiv.apply_symm_apply]
      module
    rw [hEq,norm_smul,show ‖(1/3:ℂ)‖ = 1/3 by norm_num]
    have hδ₀ : 0 ≤ D*δ := mul_nonneg hD.le hδ.le
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
    have hA := (hStep i).trans (mul_le_mul_of_nonneg_left (hs i) hD.le)
    have hB' := (hStep (e.symm i)).trans (mul_le_mul_of_nonneg_left (hs (e.symm i)) hD.le)
    linarith only [hA,hB',hδ₀]
  have hProd : ‖(F i)⁻¹‖*‖S i-F i‖ ≤ 1/2 := by
    refine (mul_le_mul (hFi i) hClose (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    have hδ' : δ ≤ 1/(2*B^4*D) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hδ' (show 0 ≤ B^4*D by positivity)).trans_eq
      (by field_simp [hB.ne',hD.ne'])
  obtain ⟨hS,hSi⟩ := isUnit_det_ginibrePerturbed_and_inverse_le (F i) (S i) (hF i)
    (by norm_num : (1/2:ℝ)<1) hProd
  refine ⟨hF i,hS,(hFi i).trans ((by nlinarith only [pow_nonneg hB.le 4] : B^4 ≤ 2*B^4).trans (le_max_left _ _)),?_ ,?_⟩
  · norm_num at hSi
    exact hSi.trans ((mul_le_mul_of_nonneg_left (hFi i) (by norm_num)).trans (le_max_left _ _))
  · exact (hStep i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ginibreFrameCoordinateSize_nonneg _))

end NHBandPoisson
