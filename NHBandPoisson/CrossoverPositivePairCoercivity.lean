module

public import NHBandPoisson.GinibreFrameLocalRemainder
public import NHBandPoisson.SchurFlagFrameCoercivity

/-! Subtracting the logarithmic Gram coboundary makes the marked
action coercive pair by pair and preserves the cyclic sum. -/

@[expose] public noncomputable section

open Matrix Asymptotics Filter
open scoped ComplexConjugate ComplexOrder Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

def crossoverFrameLeftGram (x : X) : M :=
  ginibreFrameTriangular x * (ginibreFrameTriangular x)ᴴ

def crossoverFrameInverseRightGram (x : X) : M :=
  ((ginibreFrameTriangular x)ᴴ * ginibreFrameTriangular x)⁻¹

theorem posDef_crossoverFrameLeftGram (x : X) :
    (crossoverFrameLeftGram x).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self (ginibreFrameTriangular x)
    (Matrix.vecMul_injective_iff_isUnit.mpr (isUnit_ginibreFrameTriangular x))

theorem posDef_crossoverFrameInverseRightGram (x : X) :
    (crossoverFrameInverseRightGram x).PosDef := by
  apply Matrix.PosDef.inv
  exact Matrix.PosDef.conjTranspose_mul_self (ginibreFrameTriangular x)
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_ginibreFrameTriangular x))

private theorem log_det_re_crossoverFrameInverseRightGram (x : X) :
    Real.log (crossoverFrameInverseRightGram x).det.re =
      -Real.log (crossoverFrameLeftGram x).det.re := by
  let g := ginibreFrameTriangular x
  let B := crossoverFrameLeftGram x
  have h : (gᴴ*g).det = B.det := by
    unfold B crossoverFrameLeftGram
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm]
  have hPos := Complex.pos_iff.mp (posDef_crossoverFrameLeftGram x).det_pos
  have hReal : (B.det.re : ℂ) = B.det := by
    apply Complex.ext
    · rfl
    · exact (Complex.ofReal_im _).trans hPos.2
  change Real.log ((gᴴ*g)⁻¹).det.re = _
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,h,← hReal,← Complex.ofReal_inv,
    Complex.ofReal_re,Complex.ofReal_re,Real.log_inv]

def crossoverPositivePairAction (q : ℝ) (x y : X) : ℝ :=
  ginibreFramePairAction q (x,y) - ((1-q)/3) *
    (Real.log (crossoverFrameLeftGram x).det.re - Real.log (crossoverFrameLeftGram y).det.re)

theorem crossoverPositivePairAction_lower_jensen (x y : X) {q : ℝ} (hq : 0 ≤ q) :
    let U := crossoverFrameInverseRightGram y
    let V := crossoverFrameLeftGram x
    (1-q)*(Real.log ((1/3:ℂ) • (U+1+V)).det.re -
      (Real.log U.det.re + Real.log V.det.re)/3) ≤ crossoverPositivePairAction q x y := by
  intro U V
  let C := (1/3:ℂ) • (U + 1 + V)
  have hU := posDef_crossoverFrameInverseRightGram y
  have hV := posDef_crossoverFrameLeftGram x
  have hC : C.PosDef := ((hU.add Matrix.PosDef.one).add hV).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hAve : (1:M) + ginibreFramePairDeviation (x,y) = C := by
    change 1 + (1/3:ℂ) • (((1:M) + ((ginibreFrameTriangular y)ᴴ*ginibreFrameTriangular y-1))⁻¹-1+
      (ginibreFrameTriangular x*(ginibreFrameTriangular x)ᴴ-1)) = C
    rw [show (1:M) + ((ginibreFrameTriangular y)ᴴ*ginibreFrameTriangular y-1) =
      (ginibreFrameTriangular y)ᴴ*ginibreFrameTriangular y by abel]
    change 1 + (1/3:ℂ) • (U-1+(V-1)) = (1/3:ℂ) • (U+1+V)
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have h0 := log_det_re_sub_le_trace_mul_inv_sub_card (1:M) C Matrix.PosDef.one hC
  simp only [Matrix.det_one,Complex.one_re,Real.log_one,zero_sub,Matrix.one_mul] at h0
  have hD : (((1:M) + ginibreFramePairDeviation (x,y))⁻¹-1).trace.re =
      C⁻¹.trace.re-Fintype.card I := by
    rw [hAve,Matrix.trace_sub,Complex.sub_re,Matrix.trace_one]
    simp
  have hG : Real.log (crossoverFrameLeftGram x).det.re - Real.log (crossoverFrameLeftGram y).det.re =
      Real.log U.det.re + Real.log V.det.re := by
    rw [log_det_re_crossoverFrameInverseRightGram]
    change _ = -Real.log (crossoverFrameLeftGram y).det.re + Real.log (crossoverFrameLeftGram x).det.re
    ring
  have he : crossoverPositivePairAction q x y =
      (1-q)*(Real.log C.det.re-(Real.log U.det.re+Real.log V.det.re)/3) +
        q*(Real.log C.det.re+C⁻¹.trace.re-Fintype.card I) := by
    unfold crossoverPositivePairAction ginibreFramePairAction ginibrePositiveLocalAction
    rw [hG,hD,hAve]
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg hq (by linarith only [h0]))

theorem crossoverPositivePairAction_lower (x y : X) {q : ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) :
    ((1-q)*schurScalarCoercivityConstant/2) *
        (frameMassLogSpectralCost (crossoverFrameInverseRightGram y)
          (posDef_crossoverFrameInverseRightGram y) +
         frameMassLogSpectralCost (crossoverFrameLeftGram x) (posDef_crossoverFrameLeftGram x)) ≤
      crossoverPositivePairAction q x y := by
  have h := frameMassLocalJensenGap_lower (crossoverFrameInverseRightGram y)
    (crossoverFrameLeftGram x) (posDef_crossoverFrameInverseRightGram y) (posDef_crossoverFrameLeftGram x)
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hQ)).trans
    (crossoverPositivePairAction_lower_jensen x y hq))

theorem frameMassPairJensenGap_leftGram_le_twice_inverseRight (x : X) :
    frameMassPairJensenGap (crossoverFrameLeftGram x) ≤
      2*frameMassPairJensenGap (crossoverFrameInverseRightGram x) := by
  let g := ginibreFrameTriangular x
  let U := crossoverFrameInverseRightGram x
  let V := crossoverFrameLeftGram x
  let A : M := (1/3:ℂ) • (1+(2:ℂ) • U)
  let B : M := (1/3:ℂ) • ((2:ℂ) • 1+V)
  let C : M := (1/3:ℂ) • (1+(2:ℂ) • V)
  have hU := posDef_crossoverFrameInverseRightGram x
  have hV := posDef_crossoverFrameLeftGram x
  have h₂ : (0:ℂ)<2 := Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ : (0:ℂ)<1/3 := Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩
  have hA : A.PosDef := (Matrix.PosDef.one.add (hU.smul h₂)).smul h₃
  have hB : B.PosDef := ((Matrix.PosDef.one.smul h₂).add hV).smul h₃
  have hC : C.PosDef := (Matrix.PosDef.one.add (hV.smul h₂)).smul h₃
  have hDet : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp (isUnit_ginibreFrameTriangular x)
  have hDet' : IsUnit gᴴ.det := by rw [Matrix.det_conjTranspose]; exact hDet.star
  have hConjU : g*U*gᴴ=1 := by
    change g*(gᴴ*g)⁻¹*gᴴ=1
    rw [Matrix.mul_inv_rev,← Matrix.mul_assoc g g⁻¹,Matrix.mul_nonsing_inv _ hDet,
      Matrix.one_mul,Matrix.nonsing_inv_mul _ hDet']
  have hConjA : g*A*gᴴ=B := by
    unfold A B
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,hConjU]
    change (1/3:ℂ) • (V+(2:ℂ) • 1)=_
    rw [add_comm V]
  have hDetB : B.det = A.det*V.det := by
    rw [← hConjA,Matrix.det_mul,Matrix.det_mul]
    change g.det*A.det*gᴴ.det=A.det*(g*gᴴ).det
    rw [Matrix.det_mul]
    ring
  have hLogB : Real.log B.det.re = Real.log A.det.re + Real.log V.det.re := by
    have hA' := Complex.pos_iff.mp hA.det_pos
    have hV' := Complex.pos_iff.mp hV.det_pos
    rw [hDetB,Complex.mul_re,← hA'.2,zero_mul,sub_zero,Real.log_mul hA'.1.ne' hV'.1.ne']
  let D : Fin 2 → M := ![1,C]
  have hD (i : Fin 2) : (D i).PosDef := by
    fin_cases i
    · exact Matrix.PosDef.one
    · exact hC
  have hSum : ∑ j : Fin 2, (↑(1/2:ℝ):ℂ) • D j=B := by
    rw [Fin.sum_univ_two]
    change (↑(1/2:ℝ):ℂ) • (1:M)+(↑(1/2:ℝ):ℂ) • C=B
    ext i j
    simp only [B,C,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    push_cast
    ring
  have hHalf := sum_mul_log_det_re_le_log_det_re_weighted_sum D hD (fun _ ↦ 1/2)
    (fun _ ↦ by norm_num) (by norm_num) B hB hSum
  rw [Fin.sum_univ_two] at hHalf
  change (1/2:ℝ)*Real.log ((1:M).det.re)+(1/2:ℝ)*Real.log C.det.re ≤ Real.log B.det.re at hHalf
  rw [Matrix.det_one,Complex.one_re,Real.log_one,mul_zero,zero_add,hLogB] at hHalf
  have hLU : Real.log U.det.re = -Real.log V.det.re := log_det_re_crossoverFrameInverseRightGram x
  change Real.log C.det.re - (2/3)*Real.log V.det.re ≤
    2*(Real.log A.det.re - (2/3)*Real.log U.det.re)
  rw [hLU]
  linarith only [hHalf]

set_option maxHeartbeats 900000 in
theorem crossoverPositivePairAction_lower_siteGaps (x y : X) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hBulk : q ≤ 1-δ) :
    (δ/4)*(frameMassPairJensenGap (crossoverFrameLeftGram x) +
      frameMassPairJensenGap (crossoverFrameLeftGram y)) ≤ crossoverPositivePairAction q x y := by
  let U := crossoverFrameInverseRightGram y
  let V := crossoverFrameLeftGram x
  let Y := crossoverFrameLeftGram y
  let J : M → ℝ := frameMassPairJensenGap
  have hn (A : M) (hA : A.PosDef) : 0 ≤ J A := by
    refine le_trans ?_ (frameMassPairJensenGap_lower A hA)
    exact mul_nonneg schurScalarCoercivityConstant_pos.le
      (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _))
  have hX := hn V (posDef_crossoverFrameLeftGram x)
  have hY := hn Y (posDef_crossoverFrameLeftGram y)
  have hS := frameMassPairJensenGap_leftGram_le_twice_inverseRight y
  change J Y ≤ 2*J U at hS
  have h1 : (J V+J Y)/4 ≤ (J U+J V)/2 := by linarith only [hX,hS]
  have hQ : 0 ≤ 1-q := by linarith only [hδ,hBulk]
  have hJ := frameMassLocalJensenGap_lower_pairGaps U V
    (posDef_crossoverFrameInverseRightGram y) (posDef_crossoverFrameLeftGram x)
  change (δ/4)*(J V+J Y) ≤ _
  refine (show _ ≤ (1-q)*((J V+J Y)/4) from ?_).trans
    ((mul_le_mul_of_nonneg_left (h1.trans hJ) hQ).trans (crossoverPositivePairAction_lower_jensen x y hq))
  calc
    _ = δ*((J V+J Y)/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (show δ ≤ 1-q by linarith only [hBulk])
      (div_nonneg (add_nonneg hX hY) (by norm_num : (0:ℝ) ≤ 4))

theorem sum_crossoverPositivePairAction {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (q : ℝ) (x : J → X) :
    (∑ i, crossoverPositivePairAction q (x i) (x (e.symm i))) =
      ∑ i, ginibreFramePairAction q (x i,x (e.symm i)) := by
  simp only [crossoverPositivePairAction,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp e.symm
    (fun i ↦ Real.log (crossoverFrameLeftGram (x i)).det.re),sub_self,mul_zero,sub_zero]

end NHBandPoisson
