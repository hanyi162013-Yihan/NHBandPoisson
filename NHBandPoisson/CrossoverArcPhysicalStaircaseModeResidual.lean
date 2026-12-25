module

public import NHBandPoisson.CrossoverArcPhysicalHeightSpecial
public import NHBandPoisson.CrossoverArcPhysicalStaircaseResidual
public import NHBandPoisson.CrossoverRankOneSchurSpecial
public import NHBandPoisson.CrossoverRankOneModeStaircase
public import NHBandPoisson.GinibreCompressionReindex

/-! The exact physical mode source separates into the row-multiplied arc
staircase and a spatial base residual with controlled Frobenius norm. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => F×F
local notation "I" => J×F
local notation "A" => (X×Fin l)⊕X

theorem crossoverArcSchurAmplitude_apply (b : J→ℝ) (i : J) :
    (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights
      (crossoverRankOneSchurHeights b)) (i,0) 0=
    ginibreRingFrameNormalScale l*(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ) := by
  change ginibreRingFrameNormalScale l*star (crossoverRankOneSchurHeights b i 0 0)=_
  simp [crossoverRankOneSchurHeights,crossoverRankOneScalarMatrix]

theorem crossoverArcSchurAmplitude_ne_zero (b : J→ℝ) (i : J) :
    (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights
      (crossoverRankOneSchurHeights b)) (i,0) 0≠0 := by
  rw [crossoverArcSchurAmplitude_apply]
  exact mul_ne_zero (ginibreRingFrameNormalScale_ne_zero l)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b i)).ne')

theorem crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase (b : J→ℝ) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let q (i : J) := Q (i,0) 0
    let e := crossoverRankOneModeSiteEquiv l
    crossoverRankOneModeStaircase b=(crossoverArcAmplitudeStaircase q).submatrix e e := by
  intro Q q e
  ext i j
  rw [crossoverRankOneModeStaircase_apply]
  change (Real.sqrt (crossoverRankOnePhysicalMass b (e i)):ℂ)*(if e j < e i then 1 else 0)*
    (Real.sqrt (crossoverRankOnePhysicalMass b (e j)):ℂ)⁻¹=(if e j < e i then q (e i)/q (e j) else 0)
  by_cases h : e j < e i
  · simp only [ite_eq_left h,mul_one,q,Q,crossoverArcSchurAmplitude_apply]
    rw [mul_div_mul_left _ _ (ginibreRingFrameNormalScale_ne_zero l),div_eq_mul_inv]
  · simp [h]

theorem crossoverArcAmbientRankOneSource_mode_eq_base_add_arc
    (b : J→ℝ) (a s : J→ℂ) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let q (i : J) := Q (i,0) 0
    let e := crossoverRankOneModeSiteEquiv l
    let ϕ := (ginibreCycleModeToRingIndex l X).trans (crossoverArcRankOneFlavorLayout l)
    (crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+s i)).submatrix ϕ ϕ=
      (Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel q)).submatrix e e := by
  intro Q q e ϕ
  have hq (i : J) : Q (i,0) 0≠0 := crossoverArcSchurAmplitude_ne_zero b i
  let j := Equiv.prodUnique J F
  have he : ϕ.trans j=e := by ext i; rfl
  let M := crossoverArcAmplitudeMeanKernel q
  have hD (x : J→ℂ) : Matrix.diagonal (fun i : I ↦ x i.1)=(Matrix.diagonal x).submatrix j j := by
    rw [Matrix.submatrix_diagonal_equiv]
    rfl
  have hM : (Matrix.diagonal (fun i : I ↦ a i.1)*M.submatrix Prod.fst Prod.fst)=
      (Matrix.diagonal a*M).submatrix j j := by
    rw [hD a,← Matrix.submatrix_mul_equiv _ _ j j j]
    rfl
  unfold crossoverArcAmbientRankOneSource
  rw [ginibreRingAmplitudeMean_eq_rankOneKernel Q hq a]
  change ((Matrix.diagonal (fun i : I ↦ a i.1+s i.1)-
    Matrix.diagonal (fun i : I ↦ a i.1)*M.submatrix Prod.fst Prod.fst).submatrix ϕ ϕ)=_
  rw [hM,hD (fun i ↦ a i+s i)]
  have hSite : Matrix.diagonal (fun i ↦ a i+s i)-Matrix.diagonal a*M=
      Matrix.diagonal s+Matrix.diagonal a*(1-M) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.diagonal_add a s]
    abel
  change ((Matrix.diagonal (fun i ↦ a i+s i)-Matrix.diagonal a*M).submatrix (ϕ.trans j) (ϕ.trans j))=_
  rw [he,hSite]

theorem crossoverArcAmbientRankOneSource_mul_modeStaircase
    (b : J→ℝ) (a s : J→ℂ) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let q (i : J) := Q (i,0) 0
    let e := crossoverRankOneModeSiteEquiv l
    let ϕ := (ginibreCycleModeToRingIndex l X).trans (crossoverArcRankOneFlavorLayout l)
    let Z := (crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+s i)).submatrix ϕ ϕ
    Z*crossoverRankOneModeStaircase b=
      Matrix.diagonal (s ∘ e)*crossoverRankOneModeStaircase b+
        (Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel q)*crossoverArcAmplitudeStaircase q).submatrix e e := by
  intro Q q e ϕ Z
  let B := Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel q)
  let C := crossoverArcAmplitudeStaircase q
  have hZ : Z=(Matrix.diagonal s+B).submatrix e e := crossoverArcAmbientRankOneSource_mode_eq_base_add_arc b a s
  have hC : crossoverRankOneModeStaircase b=C.submatrix e e := crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase b
  rw [hZ,hC,Matrix.submatrix_mul_equiv,Matrix.add_mul]
  change (Matrix.diagonal s*C).submatrix e e+(B*C).submatrix e e=_
  rw [← Matrix.submatrix_mul_equiv (Matrix.diagonal s) C e e e,Matrix.submatrix_diagonal_equiv]

theorem ginibreComplexFrobeniusSq_crossoverArcPhysicalStaircaseResidual_le
    (b : J→ℝ) (a s : J→ℂ) (ε : ℂ) {W B R : ℝ} (hW : 0<W) (hB₀ : 0≤B) (hR₀ : 0≤R)
    (hB : ∀ i,‖a i‖≤B)
    (hR : ∀ i e,Real.sqrt (crossoverRankOnePhysicalMass b i)/Real.sqrt (crossoverRankOnePhysicalMass b e)≤R)
    (hε : ‖ε‖≤(Real.sqrt ((l+1:ℝ)*W))⁻¹) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let e := crossoverRankOneModeSiteEquiv l
    let ϕ := (ginibreCycleModeToRingIndex l X).trans (crossoverArcRankOneFlavorLayout l)
    let Z := (crossoverArcAmbientRankOneSource Q (fun i ↦ ε*a i) (fun i ↦ ε*a i+s i)).submatrix ϕ ϕ
    ginibreComplexFrobeniusSq (Z*crossoverRankOneModeStaircase b-
      Matrix.diagonal (s ∘ e)*crossoverRankOneModeStaircase b)≤4*(B*R)^2/W := by
  intro Q e ϕ Z
  have h := crossoverArcAmbientRankOneSource_mul_modeStaircase b (fun i ↦ ε*a i) s
  dsimp only at h
  change Z*crossoverRankOneModeStaircase b=_ at h
  rw [h,add_sub_cancel_left,ginibreComplexFrobeniusSq_submatrix_equiv]
  apply ginibreComplexFrobeniusSq_crossoverArcAmplitudeStaircaseResidual_le (fun i ↦ Q (i,0) 0) a
    (crossoverArcSchurAmplitude_ne_zero b) ε hW hB₀ hR₀ hB _ hε
  intro i j
  simp only [Q,crossoverArcSchurAmplitude_apply]
  rw [mul_div_mul_left _ _ (ginibreRingFrameNormalScale_ne_zero l), ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact hR i j

end NHBandPoisson
