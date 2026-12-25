module

public import NHBandPoisson.CrossoverArcCanonicalResponseError

/-! Quantitative source and normal response bounds in the actual
centered arc chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1×Fin 1
local notation "M" => Matrix J J ℂ
local notation "S" => Matrix (J⊕J) (J⊕J) ℂ
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverArcActualCanonicalSource (b : J→ℝ) (a s : J→ℂ) : M :=
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
  let ϕ := (ginibreCycleModeToRingIndex l X).trans (crossoverArcRankOneFlavorLayout l)
  let e := (crossoverRankOneModeSiteEquiv l).symm
  ((crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+s i)).submatrix ϕ ϕ*
    crossoverRankOneModeStaircase b).submatrix e e

theorem crossoverArcActualCanonicalSource_eq_site_mul (b : J→ℝ) (a s : J→ℂ) :
    let h (i : J) := ginibreRingFrameNormalScale l*(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)
    crossoverArcActualCanonicalSource b a s=
      (Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel h))*
        crossoverArcAmplitudeStaircase h := by
  intro h
  unfold crossoverArcActualCanonicalSource
  dsimp only
  rw [crossoverArcAmbientRankOneSource_mode_eq_base_add_arc b a s,
    crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase b,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_submatrix]
  have hFrame : (fun i : J ↦ (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights
      (crossoverRankOneSchurHeights b)) (i,0) 0)=h := funext (crossoverArcSchurAmplitude_apply b)
  simp only [hFrame,Equiv.self_comp_symm,Matrix.submatrix_id_id]

theorem ginibreComplexFrobeniusSq_crossoverArcActualCanonicalSource_sub_le
    (b : J→ℝ) (a s : J→ℂ) (ε : ℂ) {W B R : ℝ} (hW : 0<W) (hB₀ : 0≤B) (hR₀ : 0≤R)
    (hB : ∀ i,‖a i‖≤B)
    (hR : ∀ i e,Real.sqrt (crossoverRankOnePhysicalMass b i)/Real.sqrt (crossoverRankOnePhysicalMass b e)≤R)
    (hε : ‖ε‖≤(Real.sqrt ((l+1:ℝ)*W))⁻¹) :
    HS (crossoverArcActualCanonicalSource b (fun i ↦ ε*a i) s-crossoverArcPhysicalCausalTop b s)≤4*(B*R)^2/W := by
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
  let e := crossoverRankOneModeSiteEquiv l
  let ϕ := (ginibreCycleModeToRingIndex l X).trans (crossoverArcRankOneFlavorLayout l)
  let Z := (crossoverArcAmbientRankOneSource Q (fun i ↦ ε*a i) (fun i ↦ ε*a i+s i)).submatrix ϕ ϕ
  let T := Matrix.diagonal (s ∘ e)*crossoverRankOneModeStaircase b
  have hTop : T.submatrix e.symm e.symm=crossoverArcPhysicalCausalTop b s := by
    unfold T
    rw [crossoverRankOneModeStaircase_eq_arcAmplitudeStaircase b]
    ext i j
    simp only [crossoverArcPhysicalCausalTop,Matrix.submatrix_apply,Matrix.diagonal_mul,
      Function.comp_apply,Equiv.apply_symm_apply,crossoverArcAmplitudeStaircase,Matrix.of_apply]
    have hE (i : J) : crossoverRankOneModeSiteEquiv l (e.symm i)=i := e.apply_symm_apply i
    simp only [hE]
    by_cases h : j < i
    · simp only [ite_eq_left h,crossoverArcSchurAmplitude_apply]
      rw [mul_div_mul_left _ _ (ginibreRingFrameNormalScale_ne_zero l)]
    · simp [h]
  rw [← hTop]
  change HS ((Z*crossoverRankOneModeStaircase b).submatrix e.symm e.symm-T.submatrix e.symm e.symm)≤_
  change HS ((Z*crossoverRankOneModeStaircase b-T).submatrix e.symm e.symm)≤_
  rw [ginibreComplexFrobeniusSq_submatrix_equiv]
  exact ginibreComplexFrobeniusSq_crossoverArcPhysicalStaircaseResidual_le b a s ε hW hB₀ hR₀ hB hR hε

theorem norm_crossoverArcMatrixInverse_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (D F : Matrix I I ℂ) (hD : IsUnit D.det) (hF : IsUnit F.det) :
    ‖D⁻¹-F⁻¹‖≤‖D⁻¹‖*‖F-D‖*‖F⁻¹‖ := by
  have h : D⁻¹-F⁻¹=D⁻¹*(F-D)*F⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc D⁻¹ F F⁻¹,Matrix.mul_nonsing_inv _ hF,
      Matrix.mul_one,Matrix.nonsing_inv_mul _ hD,Matrix.one_mul]
  rw [h]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

theorem norm_crossoverArcCenteredWeightedNormalResponse_sub_le
    (D : S) (hD : IsUnit D.det) (b y : J→ℝ) (hb : (∑ i,b i)=0)
    (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ)) (g : J→ℂ)
    {ρ : ℝ} (hρ₀ : 0≤ρ) (hρ : ρ≤1) (hSize : ∀ i,|b i|+|y i|≤ρ) :
    let F := crossoverRankOnePhysicalMass b
    let u := crossoverRankOneAngularScalar y
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let R := crossoverRankOneNormalReciprocal 0
    ‖D⁻¹*P-P*R‖≤‖D⁻¹‖*(‖D-G‖*‖P‖+3*ρ)*‖R‖ := by
  intro F u v z P G R
  let E := crossoverRankOneNormalEigenvalues 0
  have hER : E*R=1 := crossoverRankOneNormalEigenvalues_mul_reciprocal 0 (by simp)
  have hResp : D⁻¹*P-P*R=-(D⁻¹*(D*P-P*E)*R) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc D⁻¹,Matrix.nonsing_inv_mul _ hD,Matrix.one_mul]
    rw [show (D⁻¹*(P*E))*R=(D⁻¹*P)*(E*R) by simp only [Matrix.mul_assoc],hER,Matrix.mul_one,neg_sub]
  have h : D*P-P*E=(D-G)*P+(G*P-P*E) := by
    rw [Matrix.sub_mul]
    abel
  have hBound : ‖D*P-P*E‖≤‖D-G‖*‖P‖+3*ρ := by
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _)
      (norm_crossoverArcWeightedPhysicalNormalResidual_le b y hb m hy g hρ₀ hρ hSize))
  rw [hResp,norm_neg]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))

end NHBandPoisson
