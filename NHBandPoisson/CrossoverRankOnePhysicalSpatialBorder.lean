module

public import NHBandPoisson.CrossoverRankOneMixedPhysicalBorder
public import NHBandPoisson.CrossoverSpatialOutputCompression
public import NHBandPoisson.CrossoverRankOneSpatialStaircaseMinor

/-! The spatially weighted rank-one border uses the original gradient
Jacobian and the row-multiplied causal source. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K ⊕ X
local notation "M" => Matrix A A ℂ

theorem exists_crossoverRankOneSpatialBorder_complement (P : Matrix A X ℂ)
    (h : J→ℂ) (hP : Matrix.diagonal (h ∘ crossoverRankOneModeSiteEquiv l)*P≠0) :
    let V := Matrix.diagonal (h ∘ crossoverRankOneModeSiteEquiv l)*P
    let c := Real.sqrt (∑ i : A, ‖V i (0,0)‖^2)
    ∃ (L : Matrix A K ℂ) (N : Matrix A X ℂ),
      Matrix.fromCols L N∈Matrix.unitaryGroup A ℂ ∧ V=(c:ℂ) • N := by
  intro V c
  obtain ⟨i, hi⟩ : ∃ i : A, V i (0,0)≠0 := by
    by_contra! hZero
    apply hP
    ext i j
    have hj : j=(0,0) := Subsingleton.elim _ _
    subst j
    exact hZero i
  have hSum : 0<∑ j : A, ‖V j (0,0)‖^2 :=
    (sq_pos_of_pos ((norm_pos_iff).mpr hi)).trans_le
      (Finset.single_le_sum (f:=fun j : A ↦ ‖V j (0,0)‖^2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hc : 0<c := Real.sqrt_pos.mpr hSum
  have hc' : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let N := (c:ℂ)⁻¹ • V
  have hGramV : Vᴴ*V=((c:ℂ)^2) • (1:Matrix X X ℂ) := by
    ext j k
    have hj : j=(0,0) := Subsingleton.elim _ _
    have hk : k=(0,0) := Subsingleton.elim _ _
    subst j
    subst k
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_apply, ← Complex.ofReal_pow, Real.sq_sqrt hSum.le, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hGram : Nᴴ*N=1 := by
    dsimp only [N]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGramV, smul_smul]
    have hStar : star ((c:ℂ)⁻¹)=(c:ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hStar]
    have hOne : (c:ℂ)⁻¹*(c:ℂ)⁻¹*(c:ℂ)^2=1 := by field_simp
    rw [hOne, one_smul]
  obtain ⟨L,hL⟩ := exists_ginibreUnitaryColumnComplement N hGram
  exact ⟨L,N,hL,by dsimp only [N]; rw [smul_smul, mul_inv_cancel₀ hc', one_smul]⟩

theorem crossoverRankOneModeStaircase_spatial_eq_cut
    (x : Fin l→ℝ) (z : J→ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ j,x j)
    let e := crossoverRankOneModeSiteEquiv l
    Matrix.diagonal (z ∘ e)*crossoverRankOneModeStaircase b =
      (crossoverRankOneSpatialCutStaircase x z).submatrix e e := by
  intro b e
  have h : crossoverRankOneModeStaircase b=(crossoverRankOneCutStaircase x 1).submatrix e e := by
    simpa only [one_smul] using smul_crossoverRankOneModeStaircase_eq_cut x 1
  rw [h]
  ext i j
  simp only [crossoverRankOneSpatialCutStaircase, Matrix.diagonal_mul, Matrix.submatrix_apply,
    Function.comp_apply]

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 2000000 in
theorem det_crossoverRankOnePhysicalOutputCompressed_eq_spatialBorder
    (b y : J→ℝ) (Q L : Matrix A K ℂ) (N : Matrix A X ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ)
    (hL : Matrix.fromCols L N∈Matrix.unitaryGroup A ℂ)
    (R : J→ℂ) (a z c : ℂ) (h : J→ℂ) :
    let e := ginibreCycleModeToRingIndex l X
    let e₀ := crossoverRankOneModeSiteEquiv l
    let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
    let f (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let U := crossoverRankOneAngularFrame y
    let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let P := H*v
    let W := H⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
    let D : M := H*ginibreFlavoredCycleDifference l*H⁻¹
    let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g f).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g f U)).submatrix e e
    let Z := z • Matrix.diagonal (h ∘ e₀)
    let C := crossoverRankOneModeStaircase b
    let T := ginibreScalarAugmentedOperator B Θ Λ a+ginibreResidualOffDiagonal (Z*C)
    let G := Matrix.fromBlocks (Matrix.diagonal (h ∘ e₀)*P) 0 0 W
    Matrix.diagonal (h ∘ e₀)*P=c • N →
    (‖c‖^2:ℝ) • (crossoverSpecialSiteOutputCompressed B Θ Λ D Z a Q L).det=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverNormalBorderSign (K⊕K) (X⊕X)*
          (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro e e₀ g f U H v P W D B Θ Λ Z C T G hP
  obtain ⟨Y,hY,hRan,hUnit,hInv,hVol⟩ := exists_crossoverRankOnePhysicalCompressionData b Q hQ
  have h := det_crossoverSpecialSiteOutputCompressed_scaledMatchedBorder B Θ Λ D C a z c
    (h ∘ e₀) Q L Y P N W hQ hL hY hRan hInv hUnit hP
  have hX : Fintype.card X=1 := by simp
  dsimp only at h
  rw [hX, mul_one] at h
  change (‖c‖^2:ℝ) • (crossoverSpecialSiteOutputCompressed B Θ Λ D Z a Q L).det=
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (X⊕X)*
        (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) at h
  change (‖(Yᴴ*D*Q).det‖^2:ℂ)=_ at hVol
  conv_rhs at h => rw [Complex.real_smul, Complex.ofReal_pow, hVol]
  exact h

end NHBandPoisson
