module

public import NHBandPoisson.GinibreFrameQuadraticLikelihood
public import NHBandPoisson.GinibreFrameSmoothLikelihoodAgreement
public import NHBandPoisson.GinibreFrameClippingBox

/-! On the clipping box, powers of the true Taylor remainder are
integrable against the exact quadratic likelihood. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameQuadraticTangentMeasure (k n : ℕ) (q W : ℝ) :
    Measure (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
  (ginibrePositiveFrameTangentGaussian (k+1) n q W).withDensity
    (fun x ↦ ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x))

def ginibreFrameExactClosedRemainder (q : ℝ) (x : U) : ℝ :=
  let y := ginibreFrameClosedTangentField x
  ∑ i, ginibreFramePairRemainder q (y i,y ((finRotate (n+1)).symm i))

theorem ginibreFrameQuadraticTangentMeasure_univ {q W : ℝ}
    (hI : Integrable (ginibreFrameQuadraticLikelihood (k:=k) (n:=n) q W)
      (ginibrePositiveFrameTangentGaussian (k+1) n q W)) :
    ginibreFrameQuadraticTangentMeasure k n q W Set.univ =
      ENNReal.ofReal (∫ x, ginibreFrameQuadraticLikelihood q W x
        ∂ginibrePositiveFrameTangentGaussian (k+1) n q W) := by
  unfold ginibreFrameQuadraticTangentMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hI]
  exact ae_of_all _ fun x ↦ mul_nonneg (ginibreFrameDiagonalJacobian_pos _).le (Real.exp_nonneg _)

theorem exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (p : ℝ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤H →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
          ENNReal.ofReal (Real.exp (-p*W*ginibreFrameExactClosedRemainder q x))
            ∂ginibreFrameQuadraticTangentMeasure k n q W)≤ENNReal.ofReal C := by
  obtain ⟨a,C,ha,hC,hTilt⟩ :=
    exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le_of_ratio_le (H := H) hδ hδ' k 1 p
  obtain ⟨b,_,hb,_,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  refine ⟨min a b,C,lt_min ha hb,hC,?_⟩
  intro n hL q W ε hq hq' hW hε hCut hh
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let V := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let Samples := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let T := ginibreFrameScaledSmoothClosedLikelihood (k:=k) (n:=n) p ε q W
  let D := ginibreFrameQuadraticLikelihood (k:=k) (n:=n) q W
  let f (x : Samples) := ENNReal.ofReal (Real.exp (-p*W*ginibreFrameFieldClippedRemainder ε q
    (ginibreFrameClosedTangentField x)))
  let g (x : Samples) := ENNReal.ofReal (Real.exp (-p*W*ginibreFrameExactClosedRemainder q x))
  have hV : MeasurableSet V := measurableSet_ginibreFrameClippingBox ε
  have hGrad' := hGrad hq (hq'.trans (sub_le_self 1 hδ.le)) hε (hCut.trans (min_le_right _ _))
  have hRem : Measurable (ginibreFrameFieldClippedRemainder (k:=k) (n:=n) ε q) :=
    (contDiff_ginibreAdjacentSum (finRotate (n+1)) hGrad'.1).continuous.measurable.comp
      measurable_ginibreFrameFieldCoordinates
  have hf : Measurable f := (Real.continuous_exp.measurable.comp
    ((hRem.comp measurable_ginibreFrameClosedTangentField).const_mul (-p*W))).ennreal_ofReal
  have hD : Measurable (fun x ↦ ENNReal.ofReal (D x)) :=
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal
  have hEq : (∫⁻ x in V, g x ∂ν)=(∫⁻ x in V, f x ∂ν) := by
    apply setLIntegral_congr_fun hV
    intro x hx
    unfold f g ginibreFrameExactClosedRemainder
    rw [ginibreFrameFieldClippedRemainder_eq_sum _ hx]
  have hProd (x : Samples) : ENNReal.ofReal (D x)*f x=ENNReal.ofReal (T x) := by
    unfold f D T ginibreFrameQuadraticLikelihood ginibreFrameScaledSmoothClosedLikelihood
    rw [← ENNReal.ofReal_mul (mul_nonneg (ginibreFrameDiagonalJacobian_pos _).le (Real.exp_nonneg _)),
      mul_assoc,← Real.exp_add,ginibreFrameQuadraticClosureCost_eq]
    congr 3
    ring
  obtain ⟨hI,hMean⟩ := hTilt hL hq hq' hW hε (hCut.trans (min_le_left _ _)) hh
  have hTI : Integrable T μ := by simpa only [pow_one] using hI
  have hTM : (∫ x, T x ∂μ)≤C := by simpa only [pow_one] using hMean
  change (∫⁻ x in V, g x ∂ν)≤_
  rw [hEq,show ν=μ.withDensity (fun x ↦ ENNReal.ofReal (D x)) from rfl,
    restrict_withDensity hV,lintegral_withDensity_eq_lintegral_mul _ hD hf]
  simp only [Pi.mul_apply,hProd]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hTI
    (ae_of_all _ fun x ↦ (ginibreFrameScaledSmoothClosedLikelihood_pos _ _ _ _ x).le)]
  exact ENNReal.ofReal_le_ofReal hTM

theorem exists_lintegral_ginibreFrameExactClosedRemainder_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (p : ℝ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
          ENNReal.ofReal (Real.exp (-p*W*ginibreFrameExactClosedRemainder q x))
            ∂ginibreFrameQuadraticTangentMeasure k n q W)≤ENNReal.ofReal C :=
  exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le (H := 1) hδ hδ' k p

def ginibreFrameNormalizedQuadraticTangentMeasure (k n : ℕ) (q W : ℝ) :
    Measure (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
  let μ := ginibreFrameQuadraticTangentMeasure k n q W
  (μ Set.univ)⁻¹ • μ

theorem exists_lintegral_ginibreFrameExactClosedRemainder_normalized_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (p : ℝ) :
    ∃ ε₀ η C : ℝ, 0<ε₀ ∧ 0<η ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤η →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
          ENNReal.ofReal (Real.exp (-p*W*ginibreFrameExactClosedRemainder q x))
            ∂ginibreFrameNormalizedQuadraticTangentMeasure k n q W)≤ENNReal.ofReal C := by
  obtain ⟨ε₀,C,hε₀,hC,hTilt⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le hδ hδ' k p
  obtain ⟨B,hB,hMean⟩ := exists_integral_ginibreFrameQuadraticLikelihood_mean_error_le hδ hδ' k
  let η := min 1 (1/(2*B))
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  refine ⟨ε₀,η,2*C,hε₀,hη,by positivity,?_⟩
  intro n hn q W ε hq hq' hW hε hCut hh
  let h := (n+1:ℝ)/W
  let μ := ginibreFrameQuadraticTangentMeasure k n q W
  have hh₁ : h≤1 := hh.trans (min_le_left _ _)
  have hhB : h*(2*B)≤1 := (le_div_iff₀ (show 0<2*B by positivity)).mp (hh.trans (min_le_right _ _))
  obtain ⟨hI,hL⟩ := hMean hq hq' hW hh₁
  have hLo : (1/2:ℝ)≤∫ x, ginibreFrameQuadraticLikelihood (k:=k) (n:=n) q W x
      ∂ginibrePositiveFrameTangentGaussian (k+1) n q W := by
    have h' := (abs_le.mp hL).1
    nlinarith only [hhB,h']
  have hμ : (2:ℝ≥0∞)⁻¹≤μ Set.univ := by
    rw [show μ Set.univ=_ from ginibreFrameQuadraticTangentMeasure_univ hI]
    have hz : (2:ℝ≥0∞)⁻¹=ENNReal.ofReal (1/2) := by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num),
        show ENNReal.ofReal (2:ℝ)=2 by norm_num]
    exact hz ▸ ENNReal.ofReal_le_ofReal hLo
  have hInv : (μ Set.univ)⁻¹ ≤ 2 :=
    (ENNReal.inv_le_inv.mpr hμ).trans_eq (inv_inv _)
  unfold ginibreFrameNormalizedQuadraticTangentMeasure
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal (2:ℝ)=2 by norm_num]
  gcongr
  exact hTilt hn hq hq' hW hε hCut hh₁

end NHBandPoisson
