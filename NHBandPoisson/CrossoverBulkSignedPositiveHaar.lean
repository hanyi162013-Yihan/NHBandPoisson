module

public import NHBandPoisson.CrossoverSourcePositiveTranslatedHaar
public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Signed positive-chart transport for the original Schur mark.
The translated microscopic source remains in the density on both sides. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Y[" k "," l "]" => Fin l → HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 4400000 in
theorem integral_crossoverSourcePositiveHaarChart_mark_eq {k l : ℕ} (W : ℕ)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    (hW : 0<W) (F : X[k,l]→ℂ) (hF : Measurable F) :
    let Z := ginibreFrameTangentFreePartition (k+1) l q W
    let μ := ginibreFrameTrueTangentMeasure k l W q
    (∫ y : Y[k,l], (crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) q y).toReal •
      F (crossoverSourcePositiveHaarChartBack y)) =
      Z.toReal • (∫ x : X[k,l], F x ∂μ) := by
  intro Z μ
  let T := crossoverSourcePositiveHaarChart (k:=k+1) (l:=l)
  let R := crossoverSourcePositiveHaarChartBack (k:=k+1) (l:=l)
  let H := crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) q
  have hT : Measurable T := measurable_crossoverSourcePositiveHaarChart
  have hH : Measurable H := measurable_crossoverPositiveClosedHaarWeight W q
  have hLaw : (volume : Measure Y[k,l]).withDensity H = Z • μ.map T := by
    ext A hA
    rw [withDensity_apply _ hA,Measure.smul_apply,smul_eq_mul,Measure.map_apply hT hA]
    unfold μ
    rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,withDensity_apply _ (hT hA)]
    exact lintegral_crossoverPositiveClosedHaarWeight_on_eq_quadratic W hq hδ hδ₁ hBulk hW hA
  let G (y : Y[k,l]) : ℂ := F (R y)
  have hG : Measurable G := hF.comp measurable_crossoverSourcePositiveHaarChartBack
  have hTop : ∀ᵐ y ∂(volume : Measure Y[k,l]),H y<⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  calc
    _ = ∫ y,G y ∂(volume : Measure Y[k,l]).withDensity H :=
      (integral_withDensity_eq_integral_toReal_smul hH hTop G).symm
    _ = _ := by
      rw [hLaw,integral_smul_measure,integral_map hT.aemeasurable hG.aestronglyMeasurable]
      apply congrArg (fun v : ℂ ↦ Z.toReal • v)
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change F (R (T x))=F x
      rw [show R (T x)=x from crossoverSourcePositiveHaarChartBack_leftInverse x]

set_option maxHeartbeats 3700000 in
theorem integral_crossoverSourcePositiveTranslatedHaar_mark_eq {k l : ℕ} (W : ℕ)
    (a : ℂ) (C : M[k]) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 0<W) (F : X[k,l]→ℂ) (hF : Measurable F) :
    let Z := ginibreFrameTangentFreePartition (k+1) l (‖a‖^2) W
    let μ := ginibreFrameTrueTangentMeasure k l W (‖a‖^2)
    (∫ y : Y[k,l], (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal •
      F (crossoverSourcePositiveHaarChartBack y)) =
      Z.toReal • (∫ x : X[k,l], (crossoverSourcePositiveTranslatedWeight (W:ℝ) a C x).toReal • F x ∂μ) := by
  intro Z μ
  let D := crossoverSourcePositiveTranslatedWeight (k:=k) (l:=l) (W:ℝ) a C
  let G (x : X[k,l]) : ℂ := (D x).toReal • F x
  have hD : Measurable D := measurable_crossoverSourcePositiveTranslatedWeight W a C
  have hG : Measurable G := hD.ennreal_toReal.smul hF
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans
    (integral_crossoverSourcePositiveHaarChart_mark_eq W (sq_nonneg _) hδ hδ₁ hBulk hW G hG)
  simp only [crossoverSourcePositiveTranslatedHaarWeight,G,D,ENNReal.toReal_mul,mul_smul]

set_option maxHeartbeats 4700000 in
theorem integral_crossoverSourcePositiveHaarChart_mark_eq_normalized {k l : ℕ} (W : ℕ)
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    (hW : 0<W) (hμ₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0)
    (hμ₁ : ginibreFrameTrueTangentMeasure k l W q univ≠⊤)
    (F : X[k,l]→ℂ) (hF : Measurable F) :
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W q
    (∫ y : Y[k,l], (crossoverPositiveClosedHaarWeight (k:=k) (n:=l) (W:ℝ) q y).toReal •
      F (crossoverSourcePositiveHaarChartBack y)) =
      P.toReal • (∫ x : X[k,l], F x ∂μ) := by
  intro P μ
  let ν := ginibreFrameTrueTangentMeasure k l W q
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hP : P=Z*ν univ := by
    unfold ν ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ₁ hBulk hW
  have hν : ν=(ν univ) • μ := by
    change ν=(ν univ) • ((ν univ)⁻¹ • ν)
    rw [smul_smul,ENNReal.mul_inv_cancel hμ₀ hμ₁,one_smul]
  rw [integral_crossoverSourcePositiveHaarChart_mark_eq W hq hδ hδ₁ hBulk hW F hF]
  change Z.toReal • (∫ x : X[k,l], F x ∂ν) = _
  rw [hν,integral_smul_measure,smul_smul,hP,ENNReal.toReal_mul]

set_option maxHeartbeats 5200000 in
theorem integral_crossoverSourcePositiveTranslatedHaar_mark_eq_normalized {k l : ℕ} (W : ℕ)
    (a : ℂ) (C : M[k]) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 0<W) (hμ₀ : ginibreFrameTrueTangentMeasure k l W (‖a‖^2) univ≠0)
    (hμ₁ : ginibreFrameTrueTangentMeasure k l W (‖a‖^2) univ≠⊤)
    (F : X[k,l]→ℂ) (hF : Measurable F) :
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W (‖a‖^2)
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W (‖a‖^2)
    (∫ y : Y[k,l], (crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y).toReal •
      F (crossoverSourcePositiveHaarChartBack y)) =
      P.toReal • (∫ x : X[k,l], (crossoverSourcePositiveTranslatedWeight (W:ℝ) a C x).toReal • F x ∂μ) := by
  intro P μ
  let ν := ginibreFrameTrueTangentMeasure k l W (‖a‖^2)
  let Z := ginibreFrameTangentFreePartition (k+1) l (‖a‖^2) W
  have hP : P=Z*ν univ := by
    unfold ν ginibreFrameTrueTangentMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W
      (sq_nonneg _) hδ hδ₁ hBulk hW
  have hν : ν=(ν univ) • μ := by
    change ν=(ν univ) • ((ν univ)⁻¹ • ν)
    rw [smul_smul,ENNReal.mul_inv_cancel hμ₀ hμ₁,one_smul]
  rw [integral_crossoverSourcePositiveTranslatedHaar_mark_eq W a C hδ hδ₁ hBulk hW F hF]
  change Z.toReal • (∫ x : X[k,l], _ ∂ν) = _
  rw [hν,integral_smul_measure,smul_smul,hP,ENNReal.toReal_mul]

end NHBandPoisson
