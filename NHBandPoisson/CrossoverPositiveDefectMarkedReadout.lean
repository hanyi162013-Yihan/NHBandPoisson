module

public import NHBandPoisson.CrossoverPositiveDefectHaarReadout
public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! The exact positive Haar comparison also transports nonnegative
measurable observables of the free physical coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => Fin n → HermitianMatrixCoordinates (k+1)
local notation "U" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)

set_option maxHeartbeats 2300000 in
theorem lintegral_crossoverPositiveClosedHaarWeight_marked_on_eq_quadratic (W : ℕ) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {S : Set X} (hS : MeasurableSet S) (M : X → ℝ≥0∞) (hM : Measurable M) :
    let T (u : U) := (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates u)).1
    (∫⁻ y in S, crossoverPositiveClosedHaarWeight (W:ℝ) q y*M y) =
      ginibreFrameTangentFreePartition (k+1) n q W *
        (∫⁻ u in T ⁻¹' S, ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u)) *
          M (T u) ∂ginibreFrameQuadraticTangentMeasure k n q W) := by
  intro T
  let Q (u : U) := ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  let β := ginibreFrameQuadraticTangentMeasure k n q W
  let H := crossoverPositiveClosedHaarWeight (k:=k) (n:=n) (W:ℝ) q
  have hH : Measurable H := measurable_crossoverPositiveClosedHaarWeight W q
  have hT : Measurable T := (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hQ : Measurable Q := (Real.measurable_exp.comp
    ((measurable_ginibreFrameExactClosedRemainder q).const_mul _)).ennreal_ofReal
  have hMap : (volume : Measure X).withDensity H = Z • ((β.withDensity Q).map T) := by
    apply Measure.ext
    intro s hs
    rw [withDensity_apply _ hs,Measure.smul_apply,Measure.map_apply hT hs,withDensity_apply _ (hT hs)]
    exact lintegral_crossoverPositiveClosedHaarWeight_on_eq_quadratic W hq hδ hδ₁ hBulk hW hs
  let N := S.indicator M
  have hN : Measurable N := hM.indicator hS
  have h₁ := lintegral_withDensity_eq_lintegral_mul (volume : Measure X) hH hN
  rw [hMap,lintegral_smul_measure,lintegral_map hN hT] at h₁
  have h₂ := lintegral_withDensity_eq_lintegral_mul β hQ (hN.comp hT)
  change (∫⁻ u, N (T u) ∂β.withDensity Q) = ∫⁻ u, Q u*N (T u) ∂β at h₂
  rw [h₂,smul_eq_mul] at h₁
  have hLeft (y : X) : H y*N y = S.indicator (fun z => H z*M z) y := by
    by_cases h : y ∈ S <;> simp [N,h]
  have hRight (u : U) : Q u*N (T u) = (T ⁻¹' S).indicator (fun v => Q v*M (T v)) u := by
    by_cases h : T u ∈ S
    · rw [indicator_of_mem (show u ∈ T ⁻¹' S from h)]
      exact congrArg (Q u * ·) (indicator_of_mem h M)
    · rw [indicator_of_notMem (show u ∉ T ⁻¹' S from h)]
      change Q u*S.indicator M (T u) = 0
      rw [indicator_of_notMem h,mul_zero]
  simp only [Pi.mul_apply] at h₁
  simp_rw [hLeft,hRight] at h₁
  rw [lintegral_indicator hS,lintegral_indicator (hT hS)] at h₁
  exact h₁.symm

theorem lintegral_crossoverPositiveMarkedHaar_normalized (W : ℕ) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {S : Set X} (hS : MeasurableSet S) (M : X → ℝ≥0∞) (hM : Measurable M) :
    let T (u : U) := (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates u)).1
    let Z := ginibreFrameTangentFreePartition (k+1) n q W
    let ν := ginibreFrameTrueTangentMeasure k n W q
    (∫⁻ u in T ⁻¹' S, M (T u) ∂ginibreFrameNormalizedTrueTangentMeasure k n W q) =
      (ν Set.univ)⁻¹ * ((∫⁻ y in S, crossoverPositiveClosedHaarWeight (W:ℝ) q y*M y)/Z) := by
  intro T Z ν
  let β := ginibreFrameQuadraticTangentMeasure k n q W
  let Q (u : U) := ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
  have hQ : Measurable Q := (Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameExactClosedRemainder q).const_mul _)).ennreal_ofReal
  have hT : Measurable T := (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hDensity : ν = β.withDensity Q := by
    unfold ν β ginibreFrameTrueTangentMeasure ginibreFrameQuadraticTangentMeasure
    rw [← withDensity_mul _ (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal hQ]
    congr 1
    funext u
    exact ginibreFrameClosedLikelihood_eq_quadratic_mul_remainder W q u
  obtain ⟨hZ,hZ',_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=n) hq hδ hδ₁ hBulk
    (by exact_mod_cast hW : 0 < (W:ℝ))
  show (∫⁻ u in T ⁻¹' S, M (T u) ∂((ν Set.univ)⁻¹ • ν)) = _
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  let G := ∫⁻ y in S, crossoverPositiveClosedHaarWeight (W:ℝ) q y*M y
  have hG := lintegral_crossoverPositiveClosedHaarWeight_marked_on_eq_quadratic W
    hq hδ hδ₁ hBulk hW hS M hM
  change G = Z*(∫⁻ u in T ⁻¹' S, Q u*M (T u) ∂β) at hG
  have hI := setLIntegral_withDensity_eq_setLIntegral_mul β hQ (hM.comp hT) (hT hS)
  change (∫⁻ u in T ⁻¹' S, M (T u) ∂β.withDensity Q) =
    (∫⁻ u in T ⁻¹' S, Q u*M (T u) ∂β) at hI
  change (ν univ)⁻¹*(∫⁻ u in T ⁻¹' S, M (T u) ∂ν) = (ν univ)⁻¹*(G/Z)
  rw [hDensity,hI,hG,div_eq_mul_inv,mul_comm Z,mul_assoc,ENNReal.mul_inv_cancel hZ hZ',mul_one]

end NHBandPoisson
