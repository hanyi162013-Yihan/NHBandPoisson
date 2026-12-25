module

public import NHBandPoisson.CrossoverRankOneExplicitCycleNormals
public import NHBandPoisson.CrossoverStaircaseInverse
public import NHBandPoisson.GinibreCycleEdgeCompressionRange

/-! The physical scalar gradient inverse is the weighted staircase
on the complementary site and edge frames. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K ⊕ X
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix A K ℂ

def crossoverRankOneModeSiteEquiv (l : ℕ) : ((X×Fin l)⊕X)≃Fin (l+1) :=
  (ginibreCycleModeToRingIndex l X).trans
    { toFun := Prod.fst
      invFun := fun i ↦ (i,(0,0))
      left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }

private theorem crossoverRankOneCycleDifference_eq_submatrix :
    (ginibreFlavoredCycleDifference l : M)=
      (ginibreForwardShiftComplex (l+1)-1).submatrix
        (crossoverRankOneModeSiteEquiv l) (crossoverRankOneModeSiteEquiv l) := by
  let e := ginibreCycleModeEquiv l X
  ext i j
  change ((1:Matrix X X ℂ) ⊗ₖ (ginibreForwardShiftComplex (l+1)-1)) (e i) (e j)=_
  rw [Matrix.kronecker_apply,Subsingleton.elim (e j).1 (e i).1,Matrix.one_apply_eq,one_mul]
  rfl

def crossoverRankOneModeStaircase (b : J→ℝ) : M :=
  let S := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let e := crossoverRankOneModeSiteEquiv l
  S*(crossoverStaircaseMinor (id:J→J) id).submatrix e e*S⁻¹

theorem crossoverRankOneModeStaircase_apply (b : J→ℝ) (i j : A) :
    let e := crossoverRankOneModeSiteEquiv l
    let H (s : J) := (Real.sqrt (crossoverRankOnePhysicalMass b s):ℂ)
    crossoverRankOneModeStaircase b i j=
      H (e i)*(if e j<e i then 1 else 0)*(H (e j))⁻¹ := by
  intro e H
  unfold crossoverRankOneModeStaircase
  rw [crossoverRankOneCycleFrameAdjoint_eq_diagonal]
  let h (i : A) := H (e i)
  have hInv : (Matrix.diagonal h)⁻¹=Matrix.diagonal (fun i ↦ (h i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hNe (i : A) : h i≠0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b _)).ne'
    simp only [mul_inv_cancel₀ (hNe _),Matrix.diagonal_one]
  change (Matrix.diagonal h*(crossoverStaircaseMinor (id:J→J) id).submatrix e e*
    (Matrix.diagonal h)⁻¹) i j=_
  rw [hInv,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

set_option maxHeartbeats 1600000 in
/-- The compressed gradient has a right inverse given by the causal
staircase. The constant-mode correction is annihilated by the edge frame. -/
theorem inv_crossoverRankOnePhysicalGradient_compression (b : J→ℝ) (Q Y : C)
    (V : Matrix X X ℂ) (hV : IsUnit V.det) :
    let H := crossoverRankOnePhysicalFrame b
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Y (S⁻¹ᴴ*v*V)∈Matrix.unitaryGroup A ℂ →
      (Yᴴ*D*Q)⁻¹=Qᴴ*crossoverRankOneModeStaircase b*Y := by
  intro H S v D hQ hY
  let e := crossoverRankOneModeSiteEquiv l
  let G : M := ginibreFlavoredCycleDifference l
  let T := S⁻¹*Y
  let W := S⁻¹ᴴ*v*V
  let P := S*v
  let G₀ := ginibreForwardShiftComplex (l+1)-1
  let E₀ := crossoverStaircaseMinor (id:J→J) id
  let E := E₀.submatrix e e
  have hS : IsUnit S.det :=
    isUnit_det_ginibreCycleFrameAdjoint l H (crossoverRankOnePhysicalFrame_unit b)
  have hGramY := Unitary.star_mul_self_of_mem hY
  change (Matrix.fromCols Y W)ᴴ*Matrix.fromCols Y W=1 at hGramY
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at hGramY
  have hYGram : Yᴴ*Y=1 := by
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₁₁]
      using congrArg Matrix.toBlocks₁₁ hGramY
  have hWY : Wᴴ*Y=0 := by
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₁]
      using congrArg Matrix.toBlocks₂₁ hGramY
  have hvT : vᴴ*T=0 := by
    have h : Vᴴ*(vᴴ*T)=0 := by
      simpa only [W,T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hWY
    have hVH : IsUnit Vᴴ.det := by rw [Matrix.det_conjTranspose]; exact hV.star
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (vᴴ*T) hVH,h,Matrix.mul_zero]
  have hSum (j : K) : (∑ i,T i j)=0 := by
    have h := congrFun (congrFun hvT ((0,0):X)) j
    have h₀ : (star (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ))≠0 := by
      rw [Complex.star_def,Complex.conj_ofReal]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,crossoverRankOneCycleNormalColumns_apply,
      Matrix.zero_apply,v] at h
    rw [← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left h₀
  let T₀ := T.submatrix e.symm id
  have hSum₀ (j : K) : (∑ i,T₀ i j)=0 := by
    change (∑ i,T (e.symm i) j)=0
    exact (e.symm.sum_comp (fun i ↦ T i j)).trans (hSum j)
  have hT : T₀.submatrix e id=T := by
    ext i j
    simp [T₀]
  have hGE : G*E*T=T := by
    rw [← hT]
    rw [show G=G₀.submatrix e e from crossoverRankOneCycleDifference_eq_submatrix,
      show E=E₀.submatrix e e from rfl,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rw [cycleDifference_mul_crossoverStaircaseMinor_mul_of_sum_zero _ hSum₀]
  have hKer : G*v=0 := by
    let Q₀ : Matrix A K ℂ := ginibreCycleNonconstantColumns l
    let D₀ := (1:Matrix X X ℂ) ⊗ₖ ginibreCycleDifferenceNonconstant l
    have hU : Matrix.fromCols Q₀ v∈Matrix.unitaryGroup A ℂ := by
      rw [← ginibreCycleFourier_eq_fromCols]
      exact ginibreFlavoredCycleFourier_mem_unitary l
    have hD : (Matrix.fromCols Q₀ v)ᴴ*G*Matrix.fromCols Q₀ v=Matrix.fromBlocks D₀ 0 0 0 := by
      rw [← ginibreCycleFourier_eq_fromCols]
      exact ginibreFlavoredCycleFourier_diagonalizes l
    exact (ginibreKernel_of_split_conjugate G D₀ Q₀ v hU hD).1
  have hDP : D*P=0 := by
    unfold D P
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ v hS,hKer,Matrix.mul_zero]
  have hQGram : Q*Qᴴ+P*Pᴴ=1 := by
    have h := Unitary.mul_star_self_of_mem hQ
    change Matrix.fromCols Q P*(Matrix.fromCols Q P)ᴴ=1 at h
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at h
  have hDQ : D*Q*Qᴴ=D := by
    have h := congrArg (D*·) hQGram
    rw [Matrix.mul_add,← Matrix.mul_assoc D Q,← Matrix.mul_assoc D P,hDP,Matrix.zero_mul,
      add_zero,Matrix.mul_one] at h
    exact h
  let E₁ := crossoverRankOneModeStaircase b
  have hDE : D*E₁*Y=Y := by
    change (S*G*S⁻¹)*(S*E*S⁻¹)*Y=Y
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left S _ hS]
    change S*(G*(E*T))=Y
    rw [← Matrix.mul_assoc G E,hGE,Matrix.mul_nonsing_inv_cancel_left S Y hS]
  apply Matrix.inv_eq_right_inv
  change (Yᴴ*D*Q)*(Qᴴ*E₁*Y)=1
  calc
    _ = Yᴴ*(D*Q*Qᴴ)*(E₁*Y) := by simp only [Matrix.mul_assoc]
    _ = Yᴴ*(D*E₁*Y) := by rw [hDQ]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDE,hYGram]

end NHBandPoisson
