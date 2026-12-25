module

public import NHBandPoisson.GinibreCanonicalShiftedSchurIntegral
public import NHBandPoisson.GinibrePhysicalScalarAlignedIdentity
public import NHBandPoisson.CrossoverRankOneSchurDetMoment
public import NHBandPoisson.CrossoverRankOneHaarWeight
public import NHBandPoisson.GinibreRingClosedScalarChart

/-! At a single center the retained Schur integral consists of the
scalar determinant alone. The upper triangular integration has unit mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "F" => Fin 1
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => J→ComplexUnitary F
local notation "X" => GinibreHermitianComponent 1→RingIncrements (l+1)
local notation "T" => FlagLowerEntry 1→ℂ

private theorem ginibreRingPhysicalSchurCost_smul_one_rankOne (x : X) (a : ℂ) :
    ginibreRingPhysicalSchurCost x (a • (1:M))=‖a‖^2*ginibreRingPhysicalSchurCost x 1 := by
  let H := ginibreFramePhysicalPrefix x
  let F₀ := ginibreFrameSiteMass H
  let S := ginibreFrameSmoothedMass (finRotate (l+1)) H
  have hS (i : J) : (S i).IsHermitian :=
    (ginibreFrameSmoothedMass_posDef H (ginibreFramePhysicalPrefix_isUnit_det x) i).isHermitian
  have hF (i : J) : (F₀ i).IsHermitian := by
    change (H i*(H i)ᴴ).IsHermitian
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have h := ginibreSchurFrameCost_add_scalar F₀ S (0:M) a hF hS
  have hP : ginibreSchurFramePairing F₀ S (0:M) 1=0 := by
    unfold ginibreSchurFramePairing
    simp
  have hCost : ginibreSchurFrameCost F₀ S (0:M)=0 := by
    unfold ginibreSchurFrameCost ginibreSchurFramePairing
    simp
  change ginibreSchurFrameCost F₀ S (a • (1:M))=‖a‖^2*ginibreSchurFrameCost F₀ S 1
  simpa only [add_zero,hCost,hP,mul_zero,Complex.zero_re] using h

set_option maxHeartbeats 4500000 in
theorem ginibreCanonicalShiftedSchurIntegral_rankOne_eq_closedScalar
    (hL : 3≤l+1) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (W : ℝ) (x : X) (r : J→M) (Y : U) :
    let z : F→ℂ := fun _ ↦ a
    let R (i : J) := r i-ginibreRingRadialShift z Y i
    IsUnit (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
      (ginibrePhysicalFrameForward x) R Y a).det →
    ginibreCanonicalShiftedSchurIntegral a z W x r Y=ginibreRingClosedScalarNormalized a z x r Y := by
  intro z R hInv
  let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let Q := ginibreGramBlockAmplitude B
  let Qperp := ginibreGramBlockComplement B
  let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))
  have hT (t : T) : schurFlagUpperOfSpectral (fun i ↦ z i-a) t=(0:M) := by
    simpa only [z,sub_self,zero_smul] using schurFlagUpperOfSpectral_rankOne 0 t
  have hCost : ginibreRingPhysicalSchurCost x (0:M)=0 := by
    unfold ginibreRingPhysicalSchurCost ginibreSchurFrameCost ginibreSchurFramePairing
    simp
  have hWeight (t : T) : ginibreRingPhysicalSchurTriangularWeight x a z W t=1 := by
    unfold ginibreRingPhysicalSchurTriangularWeight
    rw [hT]
    dsimp only
    unfold ginibreRingPhysicalSchurMixedError
    rw [add_zero,ginibreRingPhysicalSchurCost_smul_one_rankOne,hCost]
    simp
  let : IsEmpty (FlagLowerEntry 1) := isEmpty_flagLowerEntry_one
  have hVol : (volume:Measure T)=Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  change (((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry 1)):ℝ) •
    (∫ t : T,(ginibreRingPhysicalSchurTriangularWeight x a z W t:ℂ)*
      (ginibreRingSpecialRadialFactor z (a • (1:M)+schurFlagUpperOfSpectral (fun i ↦ z i-a) t)
        Q Qperp R Y/Δ))=_
  simp_rw [hWeight,hT,add_zero,Complex.ofReal_one,one_mul]
  rw [Fintype.card_eq_zero,pow_zero,one_smul,hVol,integral_dirac]
  obtain ⟨hU,hP,hUnit,hGram⟩ := ginibreCanonicalConeFrame_aligned x
  have h := ginibreRingScalarGrade_eq_closedScalarNormalized_of_site_grams hL hδ hδ' a ha z x r Y
    Q Qperp hU hP hUnit hGram hInv
  change ginibreRingSpecialRadialFactor z (a • (1:M)) Q Qperp R Y=Δ*ginibreRingClosedScalarNormalized a z x r Y at h
  have hΔ : Δ≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ginibreTangentFourierDeterminant_pos (sq_nonneg _) hδ hδ' (by linarith only [ha]) l).ne')
  rw [h,mul_comm Δ,mul_div_cancel_right₀ _ hΔ]

set_option maxHeartbeats 4400000 in
theorem exists_ginibreCanonicalShiftedSchurIntegral_rankOne_eq_on_chart
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ d : ℝ,0<d ∧ ∀ {l : ℕ},3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (W : ℝ) (x : GinibreHermitianComponent 1→RingIncrements (l+1))
        (r ξ : Fin (l+1)→M) (Y : Fin (l+1)→ComplexUnitary F),
      (∀ i,(r i).IsHermitian) → ∀ hξ : ∀ i,(ξ i).IsHermitian,
      (∀ i,Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d ∧
        ‖r i-1‖≤d ∧ ginibreMatrixOperatorNorm (ξ i)≤d) →
      let z : F→ℂ := fun _ ↦ a
      ginibreCanonicalShiftedSchurIntegral a z W x r Y=ginibreRingClosedScalarNormalized a z x r Y := by
  obtain ⟨d,C,K,hd,_,_,H⟩ := exists_ginibreRingClosedScalar_chart hδ 0
  refine ⟨d,hd,?_⟩
  intro l hL a ha W x r ξ Y hR hξ hY hChart z
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
  have hInv := (H l hL a ha z (fun _ ↦ ha₁) 0 le_rfl hd.le (fun _ ↦ by simp [z]) x r ξ Y hR hξ hY hChart).1
  exact ginibreCanonicalShiftedSchurIntegral_rankOne_eq_closedScalar hL hδ hδ' a ha W x r Y hInv

end NHBandPoisson
