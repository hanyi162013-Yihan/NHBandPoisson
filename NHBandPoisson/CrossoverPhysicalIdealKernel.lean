module

public import NHBandPoisson.CrossoverPhysicalIdealCalibration
public import NHBandPoisson.CrossoverPhysicalBalancedKernel
public import NHBandPoisson.CrossoverPhysicalCausalKernelError

/-! The two exact zero-mode responses of the physical causal residual
give the balanced causal and anticausal kernels. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "D" => Matrix I I ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

theorem crossoverFrameDiagonal_spatialBlock (T : J→H) (i j : J) :
    ginibreRingCausalSpatialBlock (crossoverFrameDiagonal T) i j=if i=j then T i else 0 := by
  ext p q
  change (if i=j then T i p q else 0)=(if i=j then T i else 0) p q
  split_ifs <;> rfl

theorem crossoverFrameDiagonal_mul_spatialBlock (T : J→H) (E : D) (i j : J) :
    ginibreRingCausalSpatialBlock (crossoverFrameDiagonal T*E) i j=
      T i*ginibreRingCausalSpatialBlock E i j := by
  rw [ginibreRingCausalSpatialBlock_mul]
  simp only [crossoverFrameDiagonal_spatialBlock,ite_mul,Matrix.zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem crossoverFrameDiagonal_spatialBlock_mul (E : D) (T : J→H) (i j : J) :
    ginibreRingCausalSpatialBlock (E*crossoverFrameDiagonal T) i j=
      ginibreRingCausalSpatialBlock E i j*T j := by
  rw [ginibreRingCausalSpatialBlock_mul]
  simp only [crossoverFrameDiagonal_spatialBlock,mul_ite,Matrix.mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem crossoverPhysicalBalancedFrame_inverse (h : J→M) (hh : ∀ i,IsUnit (h i).det)
    (y : J→U) {s : ℂ} (hs : s≠0) :
    let P₀ i := crossoverPhysicalCausalTopFrame (h i)
    let Q₀ i := crossoverPhysicalCausalBottomFrame (h i) (y i)
    (crossoverPhysicalBalancedFrame h y s)⁻¹=
      Matrix.fromBlocks (crossoverFrameDiagonal (fun i ↦ (P₀ i)⁻¹)) 0 0
        (crossoverFrameDiagonal (fun i ↦ (s • Q₀ i)⁻¹)) := by
  intro P₀ Q₀
  have hP (i : J) : IsUnit (P₀ i).det := by
    have hi := (hh i).star
    rw [← Matrix.det_conjTranspose] at hi
    exact (ginibreKronecker_one_det_inv (h i)ᴴ hi).1
  have hQ (i : J) : IsUnit (s • Q₀ i).det := by
    have hU : IsUnit (y i).val := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose (y i)))
    have hV : IsUnit (h i)⁻¹ := (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (hh i)))
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hs).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.IsUnit.kronecker hV hU))
  apply Matrix.inv_eq_right_inv
  simp only [crossoverPhysicalBalancedFrame,show (fun i ↦ crossoverPhysicalCausalTopFrame (h i))=P₀ from rfl,
    show (fun i ↦ s • crossoverPhysicalCausalBottomFrame (h i) (y i))=(fun i ↦ s • Q₀ i) from rfl,
    Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    ← crossoverFrameDiagonal_inv P₀ hP,← crossoverFrameDiagonal_inv _ hQ,
    Matrix.mul_nonsing_inv _ (crossoverFrameDiagonal_det_isUnit P₀ hP),
    Matrix.mul_nonsing_inv _ (crossoverFrameDiagonal_det_isUnit _ hQ),Matrix.fromBlocks_one]

theorem crossoverPhysicalCausal_spatial_blocks (x : X) (D₀ B : M) (σ : ℝ) (i j : J) :
    let h := ginibreFramePhysicalPrefix x
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights h
    let E := ginibreRingCausalAmplitudeResidual Q ((σ:ℂ) • B) D₀ σ
    let Z := crossoverTensorSource D₀ B
    let T₀ i := crossoverPhysicalCausalTopFrame (h i)
    ginibreRingCausalSpatialBlock E i j=
      if j < i then (σ:ℂ) • (T₀ i*Z*(T₀ j)⁻¹) else 0 := by
  intro h Q E Z T
  ext a b
  change E (i,a) (j,b)=_
  unfold E
  rw [ginibreRingCausalAmplitudeResidual_eq_physical_frames]
  by_cases hj : j < i
  · simp only [ite_eq_left hj]
    congr 2
    unfold Z crossoverTensorSource
    rw [Matrix.kronecker_smul,Matrix.smul_kronecker,← smul_sub,Matrix.mul_smul,Matrix.smul_mul]
  · simp only [ite_eq_right hj,Matrix.zero_apply]

theorem crossoverPhysicalCausal_gauged_lower_spatial_blocks
    (x : X) (y : J→U) (D₀ B : M) (σ : ℝ) (i j : J) :
    let h := ginibreFramePhysicalPrefix x
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights h
    let E := ginibreRingCausalAmplitudeResidual Q ((σ:ℂ) • B) D₀ σ
    let Z := crossoverTensorSource D₀ B
    let T₀ i := crossoverPhysicalCausalTopFrame (h i)
    let V := (ginibreRingSiteFlavorUnitary y).val
    ginibreRingCausalSpatialBlock (-(V*Eᴴ*Vᴴ)) i j=
      if i < j then (σ:ℂ) • (((1:M) ⊗ₖ (y i).val)*(-(T₀ j*Z*(T₀ i)⁻¹)ᴴ)*((1:M) ⊗ₖ (y j).valᴴ)) else 0 := by
  intro h Q E Z T₀ V
  have hStar : Vᴴ=crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ (y i).valᴴ) := by
    unfold V
    rw [ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal,crossoverFrameDiagonal,
      Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,crossoverFrameDiagonal]
  rw [hStar,show V=crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ (y i).val)
    from ginibreRingSiteFlavorUnitary_eq_crossoverFrameDiagonal y]
  change -(ginibreRingCausalSpatialBlock (_*Eᴴ*_) i j)=_
  rw [crossoverFrameDiagonal_spatialBlock_mul,crossoverFrameDiagonal_mul_spatialBlock,
    show ginibreRingCausalSpatialBlock Eᴴ i j=(ginibreRingCausalSpatialBlock E j i)ᴴ from rfl,crossoverPhysicalCausal_spatial_blocks x D₀ B σ]
  by_cases hij : i < j
  · simp only [ite_eq_left hij,Matrix.conjTranspose_smul,show star (σ:ℂ)=(σ:ℂ) from Complex.conj_ofReal _,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,smul_neg,T₀,Z,h]
  · simp only [ite_eq_right hij,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,neg_zero]

set_option maxHeartbeats 5200000 in
theorem crossoverPhysicalZeroMode_causal_eq_balancedCut (x : X) (y : J→U) (D₀ B : M)
    {W r : ℝ} (hW : 0<W) (hr : 0<r) :
    let L := (l+1:ℝ)
    let σ := (Real.sqrt (L*W))⁻¹
    let s := (Real.sqrt ((3/2)*r):ℝ)
    let c := Real.sqrt (crossoverBrownianTime ((L/W)/r))
    let h := ginibreFramePhysicalPrefix x
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights h
    let E := ginibreRingCausalAmplitudeResidual Q ((σ:ℂ) • B) D₀ σ
    let T := crossoverPhysicalBalancedFrame h y s
    let F₀ i := ginibreFrameSiteMass h i
    let P₀ i := crossoverPositiveTensor (F₀ i) (y i)
    let Q₀ i := crossoverInverseTensor (F₀ i) (y i)
    T⁻¹*(crossoverPhysicalZeroMode (r:ℂ)*crossoverPhysicalGaugedResidual y E)*T=
      crossoverBalancedCutKernel (crossoverTensorSource D₀ B) P₀ Q₀ ((c/L:ℝ):ℂ) := by
  intro L σ s c h Q E T F₀ P₀ Q₀
  let T₀ i := crossoverPhysicalCausalTopFrame (h i)
  let Y i := crossoverPhysicalCausalBottomFrame (h i) (y i)
  let Z := crossoverTensorSource D₀ B
  let V := (ginibreRingSiteFlavorUnitary y).val
  have hL : 0<L := by unfold L; positivity
  have hs₀ : 0<s := Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)
  have hs : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs₀.ne'
  have hInv (i : J) : ((s:ℂ) • Y i)⁻¹=(s:ℂ)⁻¹ • (Y i)⁻¹ := by
    let _ : Invertible (s:ℂ) := invertibleOfNonzero hs
    have hH : IsUnit (h i)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det x i))
    have hY : IsUnit (y i).val := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose (y i)))
    have hDet : IsUnit (Y i).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.IsUnit.kronecker hH hY)
    rw [Matrix.inv_smul _ _ hDet,invOf_eq_inv]
  have hUp (i j : J) :
      ginibreRingCausalSpatialBlock E i j=if j < i then (σ:ℂ) • (T₀ i*Z*(T₀ j)⁻¹) else 0 :=
    crossoverPhysicalCausal_spatial_blocks x D₀ B σ i j
  have hLow (i j : J) :
      ginibreRingCausalSpatialBlock (-(V*Eᴴ*Vᴴ)) i j=
        if i < j then (σ:ℂ) • (((1:M) ⊗ₖ (y i).val)*(-(T₀ j*Z*(T₀ i)⁻¹)ᴴ)*((1:M) ⊗ₖ (y j).valᴴ)) else 0 :=
    crossoverPhysicalCausal_gauged_lower_spatial_blocks x y D₀ B σ i j
  have hMat : T⁻¹*(crossoverPhysicalZeroMode (r:ℂ)*crossoverPhysicalGaugedResidual y E)*T =
      Matrix.fromBlocks (0:D)
        (crossoverFrameDiagonal (fun i ↦ (T₀ i)⁻¹)*((r:ℂ)⁻¹ • E)*crossoverFrameDiagonal (fun i ↦ (s:ℂ) • Y i))
        (crossoverFrameDiagonal (fun i ↦ ((s:ℂ) • Y i)⁻¹)*((3/2:ℂ) • (-(V*Eᴴ*Vᴴ)))*
          crossoverFrameDiagonal T₀) 0 := by
    rw [show T⁻¹=Matrix.fromBlocks (crossoverFrameDiagonal (fun i ↦ (T₀ i)⁻¹)) 0 0
      (crossoverFrameDiagonal (fun i ↦ ((s:ℂ) • Y i)⁻¹)) from
      crossoverPhysicalBalancedFrame_inverse h (ginibreFramePhysicalPrefix_isUnit_det x) y hs]
    simp only [T,crossoverPhysicalBalancedFrame,crossoverPhysicalZeroMode,crossoverPhysicalGaugedResidual,V,T₀,Y,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.smul_mul,Matrix.one_mul,
      smul_zero,add_zero,zero_add]
  rw [hMat]
  ext (⟨i,p⟩|⟨i,p⟩) (⟨j,q⟩|⟨j,q⟩)
  · rfl
  · change (ginibreRingCausalSpatialBlock
      (crossoverFrameDiagonal (fun i ↦ (T₀ i)⁻¹)*((r:ℂ)⁻¹ • E)*crossoverFrameDiagonal (fun i ↦ (s:ℂ) • Y i))
      i j) p q=_
    rw [crossoverFrameDiagonal_spatialBlock_mul, crossoverFrameDiagonal_mul_spatialBlock,
      show ginibreRingCausalSpatialBlock ((r:ℂ)⁻¹ • E) i j=
        (r:ℂ)⁻¹ • ginibreRingCausalSpatialBlock E i j from rfl,hUp]
    by_cases hij : j < i
    · have h₀ := (crossoverPhysicalCausal_balanced_blocks (h i) (h j) (y i) (y j) Z
        (ginibreFramePhysicalPrefix_isUnit_det x i) hL hW hr).1
      change ((σ*r⁻¹*s:ℝ):ℂ) • ((T₀ i)⁻¹*(T₀ i*Z*(T₀ j)⁻¹)*Y j)=_ at h₀
      simp only [ite_eq_left hij,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      rw [show (s:ℂ)*((r:ℂ)⁻¹*(σ:ℂ))=((σ*r⁻¹*s:ℝ):ℂ) by push_cast; ring,h₀]
      simp only [crossoverBalancedCutKernel,Matrix.fromBlocks_apply₁₂,crossoverBlockCausalOuter,
        ite_eq_left hij,Matrix.one_mul,P₀,Q₀,F₀,ginibreFrameSiteMass]
      rfl
    · simp [hij,crossoverBalancedCutKernel,crossoverBlockCausalOuter]
  · change (ginibreRingCausalSpatialBlock
      (crossoverFrameDiagonal (fun i ↦ ((s:ℂ) • Y i)⁻¹)*((3/2:ℂ) • (-(V*Eᴴ*Vᴴ)))*crossoverFrameDiagonal T₀)
      i j) p q=_
    rw [crossoverFrameDiagonal_spatialBlock_mul, crossoverFrameDiagonal_mul_spatialBlock,
      show ginibreRingCausalSpatialBlock ((3/2:ℂ) • (-(V*Eᴴ*Vᴴ))) i j=
        (3/2:ℂ) • ginibreRingCausalSpatialBlock (-(V*Eᴴ*Vᴴ)) i j from rfl,hLow,hInv]
    by_cases hij : i < j
    · have h₀ := (crossoverPhysicalCausal_balanced_blocks (h i) (h j) (y i) (y j) Z
        (ginibreFramePhysicalPrefix_isUnit_det x i) hL hW hr).2
      change ((σ*((3/2)/s):ℝ):ℂ) • ((Y i)⁻¹*
        (((1:M) ⊗ₖ (y i).val)*(-(T₀ j*Z*(T₀ i)⁻¹)ᴴ)*((1:M) ⊗ₖ (y j).valᴴ))*T₀ j)=_ at h₀
      simp only [ite_eq_left hij,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      rw [show ((3/2:ℂ)*(σ:ℂ))*(s:ℂ)⁻¹=((σ*((3/2)/s):ℝ):ℂ) by push_cast; ring,h₀]
      simp only [crossoverBalancedCutKernel,Matrix.fromBlocks_apply₂₁,crossoverBlockAntiCausalOuter,
        ite_eq_left hij,Matrix.one_mul,Matrix.neg_apply,P₀,F₀,ginibreFrameSiteMass]
      rfl
    · simp [hij,crossoverBalancedCutKernel,crossoverBlockAntiCausalOuter]
  · rfl

end NHBandPoisson
