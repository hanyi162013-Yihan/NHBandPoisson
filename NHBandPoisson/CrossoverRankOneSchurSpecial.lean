module

public import NHBandPoisson.CrossoverRankOneExactPhysicalCompression
public import NHBandPoisson.GinibreRingAmplitudeComplement
public import NHBandPoisson.GinibreRingSpecialEdgeCompression
public import NHBandPoisson.GinibreScalarComplementInvariance

/-! The conditional rank-one Schur special factor is the
physical site compression for the positive amplitude frame. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => Fin 1 × Fin 1
local notation "P" => Fin (1*l)
local notation "M" => Matrix F F ℂ
local notation "I" => J × F
local notation "A" => ((X × Fin l) ⊕ X)
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverScalarSourceShift {I₀ : Type*} [DecidableEq I₀] (t : ℂ) :
    Matrix (I₀ ⊕ I₀) (I₀ ⊕ I₀) ℂ :=
  Matrix.fromBlocks 0 (t • (1:Matrix I₀ I₀ ℂ)) (-(t • (1:Matrix I₀ I₀ ℂ))ᴴ) 0

private theorem crossoverScalarSourceShift_submatrix {I₀ K : Type*}
    [DecidableEq I₀] [DecidableEq K] (e : I₀≃K) (t : ℂ) :
    (crossoverScalarSourceShift (I₀:=K) t).submatrix (e.sumCongr e) (e.sumCongr e)=
      crossoverScalarSourceShift (I₀:=I₀) t := by
  ext (i|i) (j|j) <;> simp [crossoverScalarSourceShift,Matrix.submatrix_apply,Matrix.one_apply,e.injective.eq_iff]

def crossoverRankOneMixedSiteDeterminant (b y : J → ℝ) (a z : ℂ)
    (Q₀ : Matrix A (X × Fin l) ℂ) (R : J → ℂ) : ℂ :=
  (crossoverRankOneSiteMatrix b y a Q₀ R+crossoverScalarSourceShift (z-a)).det

def crossoverRankOneSchurHeights (b : J → ℝ) (i : J) : M :=
  crossoverRankOneScalarMatrix (Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)

private theorem isUnit_det_crossoverRankOneSchurHeights (b : J → ℝ) (i : J) :
    IsUnit (crossoverRankOneSchurHeights b i).det := by
  rw [crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix,Matrix.det_smul,
    Matrix.det_one,Fintype.card_fin,pow_one,mul_one]
  exact IsUnit.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b i)).ne')

private theorem crossoverRankOneSchurHeights_tensor (b : J → ℝ) (i : J) :
    crossoverRankOneSchurHeights b i ⊗ₖ (1:M)=crossoverRankOnePhysicalFrame b i := by
  rw [crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix,
    Matrix.smul_kronecker,Matrix.one_kronecker_one]
  rfl

private theorem sqrt_crossoverRankOnePhysicalMass_ratio (b : J → ℝ) (hb : (∑ i, b i)=0) (i : J) :
    Real.sqrt (crossoverRankOnePhysicalMass b (finRotate (l+1) i))/
      Real.sqrt (crossoverRankOnePhysicalMass b i)=Real.exp (b i/2) := by
  rw [← Real.sqrt_div (crossoverRankOnePhysicalMass_pos _ _).le,
    crossoverRankOnePhysicalMass_ratio b hb i,
    ← show (Real.exp (b i/2))^2=Real.exp (b i) by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring,
    Real.sqrt_sq (Real.exp_nonneg _)]

private theorem crossoverRankOneSchurHeights_next (b : J → ℝ) (hb : (∑ i, b i)=0) (i : J) :
    (crossoverRankOneSchurHeights b i)⁻¹*crossoverRankOneSchurHeights b (finRotate (l+1) i) =
      crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ) := by
  unfold crossoverRankOneSchurHeights crossoverRankOneScalarMatrix
  rw [ginibreMatrix_inv_smul_one_finOne,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,← div_eq_mul_inv,← Complex.ofReal_div,sqrt_crossoverRankOnePhysicalMass_ratio b hb]

private theorem crossoverRankOneSchurHeights_prev (b : J → ℝ) (hb : (∑ i, b i)=0) (i : J) :
    (crossoverRankOneSchurHeights b i)⁻¹*crossoverRankOneSchurHeights b (Prev i) =
      crossoverRankOneScalarMatrix (Real.exp (-b (Prev i)/2):ℂ) := by
  have h := sqrt_crossoverRankOnePhysicalMass_ratio b hb (Prev i)
  rw [Equiv.apply_symm_apply] at h
  unfold crossoverRankOneSchurHeights crossoverRankOneScalarMatrix
  rw [ginibreMatrix_inv_smul_one_finOne,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,← div_eq_mul_inv,← Complex.ofReal_div,← inv_div,h,← Real.exp_neg]
  congr 3
  ring

set_option maxHeartbeats 2900000 in
theorem exists_crossoverRankOneSchurSpecialFactor_eq_mixedSiteDeterminant (hL : 3≤l+1)
    (b : J → ℝ) (hb : (∑ i,b i)=0) (U : Matrix I P ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
       U*Uᴴ+V*Vᴴ=1) :
    ∃ Q₀ : Matrix A (X × Fin l) ℂ,
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      ∀ (y : J → ℝ) (R : J → ℂ) (a z : ℂ),
        ginibreRingSpecialRadialFactor (fun _ : F ↦ z) (a • (1:M))
          (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b))
          U (fun i ↦ crossoverRankOneScalarMatrix (R i)) (crossoverRankOneAngularFrame y) =
        crossoverRankOneMixedSiteDeterminant b y a z Q₀ R := by
  let H := crossoverRankOneSchurHeights b
  let e := ginibreCycleModeToRingIndex l X
  let f := ginibreRingModeComplementEquiv l 1
  let U₀ := (U ⊗ₖ (1:M)).submatrix layout id
  let Q := U₀.submatrix e id
  let Q₀ := Q.submatrix id f
  let C := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*ginibreCycleNormalColumns l
  have hTensor : (fun i ↦ H i ⊗ₖ (1:M))=crossoverRankOnePhysicalFrame b :=
    funext (crossoverRankOneSchurHeights_tensor b)
  have hGram := (ginibreRingAmplitudeComplement_mode_grams H U hU hP).2
  rw [hTensor] at hGram
  have hP₀ : Q₀*Q₀ᴴ=Q*Qᴴ := by
    simp only [Q₀,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  have hQ₀ : Matrix.fromCols Q₀ C∈Matrix.unitaryGroup A ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.fromCols Q₀ C*(Matrix.fromCols Q₀ C)ᴴ=1
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows,hP₀]
    exact hGram
  refine ⟨Q₀,hQ₀,?_⟩
  intro y R a z
  let Y := crossoverRankOneAngularFrame y
  let Xr (i : J) := crossoverRankOneScalarMatrix (R i)
  have hH := isUnit_det_crossoverRankOneSchurHeights b
  have hMass (i : J) := isUnit_det_ginibreFrameSmoothedMass H hH i
  let t := z-a
  have hz : Matrix.diagonal (fun _ : F ↦ z)=a • (1:M)+((1:ℝ):ℂ) • (t • (1:M)) := by
    ext i j
    have hij : j=i := Subsingleton.elim _ _
    subst j
    simp [t]
  have hDet := det_ginibreRingSpecialRadialFactor_eq_edgeCompression hL H hH hMass
    (ginibreRingFrameNormalScale_ne_zero l) (fun _ ↦ z) a 0 (t • (1:M)) 1 U hU Xr Y hz
  have hE :
      (ginibreRingResidualBlock (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H)
        0 (t • (1:M)) 1).submatrix layout layout=t • 1 := by
    simp [ginibreRingResidualBlock,ginibreAmbientFlagMean,Matrix.kronecker_smul]
    change t • ((1:Matrix (I × F) (I × F) ℂ).submatrix layout layout)=_
    rw [Matrix.submatrix_one_equiv]
  have hU₀ : U₀ᴴ*U₀=1 := by
    simp only [U₀,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,hU,Matrix.one_mul,Matrix.one_kronecker_one]
  have hShift : U₀ᴴ*
      (ginibreRingResidualBlock (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H)
        0 (t • (1:M)) 1).submatrix layout layout*U₀=t • 1 := by
    rw [hE,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU₀]
  dsimp only at hDet
  simp only [add_zero] at hDet
  let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b (Prev i)/2):ℂ)
  let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  have hg : (fun i : J ↦ (H i)⁻¹*H (Prev i))=g := funext (crossoverRankOneSchurHeights_prev b hb)
  have hh : (fun i : J ↦ (H i)⁻¹*H (finRotate (l+1) i))=h := funext (crossoverRankOneSchurHeights_next b hb)
  rw [hg,hh] at hDet
  let B := ginibreRingFlavorDiagonal (fun i ↦ Xr i*(Y i).val)
  let Θ := ginibreRingThetaMatrix g h
  let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
  let D := ginibreRingFlavoredFrameDifference H
  let Z := U₀ᴴ*(ginibreRingResidualBlock
    (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H)
    0 (t • (1:M)) 1).submatrix layout layout*U₀
  change _=(ginibreSpecialSiteCompressed B Θ K D a U₀+Matrix.fromBlocks 0 Z (-Zᴴ) 0).det at hDet
  rw [show Z=t • 1 from hShift] at hDet
  change _=(ginibreSpecialSiteCompressed B Θ K D a U₀+crossoverScalarSourceShift t).det at hDet
  have hD := ginibreRingFlavoredFrameDifference_in_modes H
  dsimp only at hD
  rw [hTensor] at hD
  rw [← ginibreSpecialSiteCompressed_submatrix_rows B Θ K D a U₀ e,hD] at hDet
  let E := f.sumCongr f
  let B₀ := B.submatrix e e
  let Θ₀ := Θ.submatrix e e
  let K₀ := K.submatrix e e
  let D₀ := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*ginibreFlavoredCycleDifference l*
    (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b))⁻¹
  have hSum :
      (ginibreSpecialSiteCompressed B₀ Θ₀ K₀ D₀ a Q+crossoverScalarSourceShift t).submatrix E E =
        ginibreSpecialSiteCompressed B₀ Θ₀ K₀ D₀ a Q₀+crossoverScalarSourceShift t := by
    change (ginibreSpecialSiteCompressed B₀ Θ₀ K₀ D₀ a Q).submatrix E E+
      (crossoverScalarSourceShift t).submatrix E E=_
    rw [← ginibreSpecialSiteCompressed_submatrix_cols B₀ Θ₀ K₀ D₀ a Q f,
      crossoverScalarSourceShift_submatrix]
  unfold crossoverRankOneMixedSiteDeterminant
  change _=(ginibreSpecialSiteCompressed B₀ Θ₀ K₀ D₀ a Q₀+crossoverScalarSourceShift t).det
  rw [← hSum,Matrix.det_submatrix_equiv_self]
  exact hDet

theorem exists_crossoverRankOneSchurSpecialFactor_eq_siteDeterminant (hL : 3≤l+1)
    (b : J → ℝ) (hb : (∑ i,b i)=0) (U : Matrix I P ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
       U*Uᴴ+V*Vᴴ=1) :
    ∃ Q₀ : Matrix A (X × Fin l) ℂ,
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      ∀ (y : J → ℝ) (R : J → ℂ) (a : ℂ),
        ginibreRingSpecialRadialFactor (fun _ : F ↦ a) (a • (1:M))
          (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b))
          U (fun i ↦ crossoverRankOneScalarMatrix (R i)) (crossoverRankOneAngularFrame y) =
        crossoverRankOneSiteDeterminant b y a Q₀ R := by
  obtain ⟨Q₀,hQ,hFactor⟩ := exists_crossoverRankOneSchurSpecialFactor_eq_mixedSiteDeterminant hL b hb U hU hP
  refine ⟨Q₀,hQ,fun y R a ↦ ?_⟩
  simpa [crossoverRankOneMixedSiteDeterminant,crossoverScalarSourceShift,crossoverRankOneSiteDeterminant]
    using hFactor y R a a

end NHBandPoisson
