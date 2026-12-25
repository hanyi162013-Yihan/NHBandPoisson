module

public import NHBandPoisson.CrossoverArcPhysicalHeightSpecial
public import NHBandPoisson.CrossoverArcPhysicalAmbientBorder
public import NHBandPoisson.CrossoverRankOneSchurSpecial

/-! The actual rank-one arc companion special factor has the physical
staircase and the two transported normals in mode coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => F×F
local notation "I" => J×F
local notation "S" => J×X
local notation "P" => Fin l
local notation "K" => X×P
local notation "A" => K⊕X
local notation "M" => Matrix F F ℂ

private theorem arcSchurHeights_unit (b : J→ℝ) (i : J) : IsUnit (crossoverRankOneSchurHeights b i).det := by
  rw [Matrix.det_fin_one,crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,isUnit_iff_ne_zero]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b i)).ne'

private theorem arcSchurHeights_tensor (b : J→ℝ) (i : J) :
    crossoverRankOneSchurHeights b i ⊗ₖ (1:M)=crossoverRankOnePhysicalFrame b i := by
  rw [crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix,Matrix.smul_kronecker,Matrix.one_kronecker_one]
  rfl

private theorem arcReindexCompression {T V U W : Type*} [Fintype T] [Fintype V]
    (e : V≃T) (f : W≃U) (L H : Matrix T U ℂ) (B : Matrix T T ℂ) :
    (Lᴴ*B*H).submatrix f f=(L.submatrix e f)ᴴ*(B.submatrix e e)*(H.submatrix e f) := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

private theorem arcModeUnitary (e : A≃I) (f : K≃P) (j : X≃F) (L : Matrix I P ℂ) (N : Matrix I F ℂ)
    (h : (Matrix.fromCols N L)ᴴ*Matrix.fromCols N L=1) :
    Matrix.fromCols (L.submatrix e f) (N.submatrix e j)∈Matrix.unitaryGroup A ℂ := by
  let g := (f.sumCongr j).trans (Equiv.sumComm P F)
  have hMat : Matrix.fromCols (L.submatrix e f) (N.submatrix e j)=(Matrix.fromCols N L).submatrix e g := by
    ext i (p|p) <;> rfl
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Matrix.fromCols (L.submatrix e f) (N.submatrix e j))ᴴ*
    Matrix.fromCols (L.submatrix e f) (N.submatrix e j)=1
  rw [hMat,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 4900000 in
theorem det_ginibreFormalSpatialRankOneSpecial_eq_modeBorder (hSize : 3≤l+1)
    (b : J→ℝ) (Q₀ : Matrix I F ℂ) (L U : Matrix I P ℂ)
    (a g : J→ℂ) (w r : ℂ) (R : J→M) (Y : J→ComplexUnitary F) :
    let H := crossoverRankOneSchurHeights b
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let z (i : J) := a i+w*g i
    let Xr (i : J) := R i*(Y i).val
    let e := ginibreCycleModeToRingIndex l X
    let ϕ := e.trans (crossoverArcRankOneFlavorLayout l)
    let B := (ginibreRingFlavorDiagonal Xr).submatrix e e
    let C := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks
      (fun i ↦ (H i)⁻¹*H ((finRotate (l+1)).symm i)) (fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) Y)).submatrix e e
    let Z := (crossoverArcAmbientRankOneSource Q a z).submatrix ϕ ϕ
    let H₀ := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let G := Matrix.fromBlocks (Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*(H₀*v)) 0 0
      (H₀⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b)
    let T := Matrix.fromBlocks B 0 0 C+ginibreResidualOffDiagonal (Z*crossoverRankOneModeStaircase b)
    (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1 →
    (Matrix.fromCols Q U)ᴴ*Matrix.fromCols Q U=1 →
    r • Q₀=Matrix.diagonal (fun i : I ↦ g i.1)*Q →
    (‖r‖^2:ℝ) • (ginibreFormalSpecialMatrix (RingHom.id ℂ)
      (ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q L U
        (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1)))
      (fun _ : F ↦ 0) (fun i ↦ Lᴴ*ginibreRingAmplitudeBlock i*L)
      (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U) Xr (fun i ↦ (Y i).valᴴ)).det=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverNormalBorderSign (K⊕K) (X⊕X)*
          (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro H Q z Xr e ϕ B C Z H₀ v G T hL hU hW
  let f : K≃P :=
    {toFun := Prod.snd, invFun := fun i ↦ ((0,0),i),
      left_inv := fun i ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl}
  let j := Equiv.prodUnique F F
  let U' := U.submatrix ϕ f
  let L' := L.submatrix ϕ f
  let Q' := Q.submatrix ϕ j
  let N' := Q₀.submatrix ϕ j
  let D := H₀*ginibreFlavoredCycleDifference l*H₀⁻¹
  have hTensor : (fun i ↦ H i ⊗ₖ (1:M))=crossoverRankOnePhysicalFrame b := funext (arcSchurHeights_tensor b)
  have hQ' : Q'=H₀*v := by
    have hQm := ginibreRingAmplitudeFrame_in_modes H
    dsimp only at hQm
    rw [hTensor] at hQm
    rw [← hQm]
    ext i p
    change Q ((e i).1,(e i).2.1) p.1=Q ((e i).1,(e i).2.1) p.1*(1:M) (e i).2.2 p.2
    rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim (e i).2.2 p.2),mul_one]
  have hMode := ginibreRingFlavoredFrameDifference_in_modes H
  dsimp only at hMode
  rw [hTensor] at hMode
  have hN : Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*(H₀*v)=r • N' := by
    rw [← hQ']
    have hh := congrArg (fun M₀ : Matrix I F ℂ ↦ M₀.submatrix ϕ j) hW.symm
    rw [← Matrix.submatrix_mul_equiv _ _ ϕ ϕ j,Matrix.submatrix_diagonal_equiv] at hh
    exact hh
  have hq (i : J) : Q (i,0) 0≠0 := by
    have hHi : H i 0 0=(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ) := by
      simp [H,crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix]
    change ginibreRingFrameNormalScale l*star (H i 0 0)≠0
    rw [hHi,Complex.star_def,Complex.conj_ofReal]
    exact mul_ne_zero (ginibreRingFrameNormalScale_ne_zero l)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b i)).ne')
  have hMatch : L'ᴴ*Z*(H₀*v)=0 := by
    have hS := crossoverArcAmbientRankOneSource_annihilates_compressed_normal Q Q₀ L a g w r hq hL hW
    rw [← hQ']
    dsimp only [L',Z,Q']
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,hS,Matrix.submatrix_zero]
    rfl
  have hUnits := arcSchurHeights_unit b
  have hC := det_ginibreFormalSpatialRankOneSpecial_eq_heightEdgeCompression hSize H hUnits
    (isUnit_det_ginibreFrameSmoothedMass H hUnits) (ginibreRingFrameNormalScale_ne_zero l) L U a z R Y
  dsimp only at hC
  rw [hC]
  let π := crossoverArcRankOneFlavorLayout l
  let B₀ := ginibreRingFlavorDiagonal Xr
  let D₀ := ginibreRingFlavoredFrameDifference H
  let C₀ := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks
    (fun i ↦ (H i)⁻¹*H ((finRotate (l+1)).symm i)) (fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) Y)
  let Z₀ := (crossoverArcAmbientRankOneSource Q a z).submatrix π π
  let V := L.submatrix π id
  let W := U.submatrix π id
  let M₀ := Matrix.fromBlocks (Vᴴ*B₀*V) (Vᴴ*Z₀*W) (-(Vᴴ*Z₀*W)ᴴ) (Wᴴ*(D₀ᴴ*C₀*D₀)*W)
  change (‖r‖^2:ℝ) • M₀.det=_
  have hCov : (D₀ᴴ*C₀*D₀).submatrix e e=Dᴴ*C*D := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e e,← Matrix.submatrix_mul_equiv _ _ e e e,
      ← Matrix.conjTranspose_submatrix,hMode]
  have hVE : V.submatrix e f=L' := rfl
  have hWE : W.submatrix e f=U' := rfl
  have hZE : Z₀.submatrix e e=Z := rfl
  have hB₁ := arcReindexCompression e f V V B₀
  have hT₁ := arcReindexCompression e f V W Z₀
  have hC₁ := arcReindexCompression e f W W (D₀ᴴ*C₀*D₀)
  rw [hVE] at hB₁ hT₁
  rw [hWE] at hT₁ hC₁
  rw [hZE] at hT₁
  rw [hCov] at hC₁
  have hAdj : (-(Vᴴ*Z₀*W)ᴴ).submatrix f f=-(L'ᴴ*Z*U')ᴴ := by
    change -((Vᴴ*Z₀*W)ᴴ.submatrix f f)=_
    rw [← Matrix.conjTranspose_submatrix,hT₁]
  let F' := f.sumCongr f
  have hM : M₀.submatrix F' F' = Matrix.fromBlocks (L'ᴴ*B*L') (L'ᴴ*Z*U') (-(L'ᴴ*Z*U')ᴴ)
      (U'ᴴ*(Dᴴ*C*D)*U') := by
    ext (i|i) (k|k)
    · exact congrFun (congrFun hB₁ i) k
    · exact congrFun (congrFun hT₁ i) k
    · exact congrFun (congrFun hAdj i) k
    · exact congrFun (congrFun hC₁ i) k
  rw [← Matrix.det_submatrix_equiv_self F' M₀,hM]
  exact det_crossoverRankOnePhysicalAmbientSource_eq_spatialBorder b U' L' N' B C Z g r
    (hQ' ▸ arcModeUnitary ϕ f j U Q hU) (arcModeUnitary ϕ f j L Q₀ hL) hN hMatch

end NHBandPoisson
