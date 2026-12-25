module

public import NHBandPoisson.CrossoverSpatialFiniteHaarResponse
public import NHBandPoisson.CrossoverSpatialGramResponse

/-! Exact transfer of finite microscopic Haar response tests to the
normalized positive-frame and radial-angular coordinate measures. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1) → ℂ
local notation "G[" k "," l "]" => (J[l] → M[k]) × P[k]

def crossoverSpatialMicroscopicScale (l W : ℕ) : ℂ :=
  ((Real.sqrt ((l+1:ℝ)*(W:ℝ)))⁻¹ : ℝ)

theorem crossoverSpatialMicroscopicScale_ne_zero (l : ℕ) {W : ℕ} (hW : 0 < W) :
    crossoverSpatialMicroscopicScale l W ≠ 0 := by
  unfold crossoverSpatialMicroscopicScale
  exact Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'

def crossoverSpatialPolarResponseRatio (k l W : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((crossoverSpatialRadialPolarNormalization k l W).toReal /
    (ginibreTangentFourierDeterminant l 0)^((k+1)*(k+1)))

theorem crossoverSpatialPolarResponseRatio_ne_zero_ne_top (k l W : ℕ) (hW : k+1 < W) :
    crossoverSpatialPolarResponseRatio k l W ≠ 0 ∧ crossoverSpatialPolarResponseRatio k l W ≠ ⊤ := by
  obtain ⟨h0,hF⟩ := crossoverSpatialRadialPolarNormalization_ne_zero_ne_top k l W hW
  have hD := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l
  exact ⟨(ENNReal.ofReal_pos.mpr (div_pos (ENNReal.toReal_pos h0 hF) (pow_pos hD _))).ne',
    ENNReal.ofReal_ne_top⟩

set_option maxHeartbeats 13000000 in
theorem crossoverSpatialMicroscopicHaarResponse_mul_ratio (k l m p : ℕ) (hp : 0 < p)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (u : ComplexUnitary R[k,m])
    (ξ : F[k] → ℂ) (v : P[k]) (a : J[l] → ℂ)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) (schurFlagRingPivots d (Nat.le_add_right (k+1) p)))
      (schurFlagUnitaryColumns u) j).det ≠ 0) :
    let W := (k+1)+p
    let c := crossoverSpatialMicroscopicScale l W
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let σ := (6*(W:ℝ≥0))⁻¹
    let Q := schurFlagUnitaryColumns u
    let G (i : J[l]) := schurFlagRingBlockMass d Q i
    let D₀ := schurFlagRingSpatialConstraintDensity d q σ Q 0
    let F₀ := crossoverSpatialFiniteHaarResponse d q σ (fun i ↦ c*a i) u (fun i ↦ c*ξ i) (c • v)
    (D₀ ≠ 0 → Integrable (fun R ↦ crossoverSpatialGramCoordinateWeight k l W ξ a ((G,v),R))
      (crossoverSpatialFullRadialAngularMeasure k l W)) →
    crossoverSpatialPolarResponseRatio k l W * F₀ =
      D₀ * crossoverSpatialGramDividedResponse k l W ξ a (G,v) := by
  intro W c q σ Q G D₀ F₀ hInt
  let B := schurFlagUpperOfSpectral ξ v
  let s := crossoverSpatialCanonicalGramGaussianPin W G B a
  let K := crossoverSpatialRadialPolarNormalization k l W
  let D := (ginibreTangentFourierDeterminant l 0)^((k+1)*(k+1))
  let ν := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let z := ∫ X : J[l] → M[k], ∫ Y : J[l] → ComplexUnitary F[k],
    crossoverSpatialCanonicalRawPolarPin W G ξ B a X Y ∂μ ∂ν
  have hW : 0 < W := by unfold W; omega
  have hWp : k+1 < W := by unfold W; omega
  have hF : F₀ = (D₀ * ENNReal.ofReal s) * ENNReal.ofReal z.re := by
    let z₀ (i : F[k]) := c*ξ i
    let δ (i : J[l]) := c*a i
    let T := schurFlagRingShiftedSpectralMatrices (schurFlagUpperOfSpectral z₀ (c • v)) δ
    let Q₁ := ginibreRingCanonicalAmplitude d u
    let V₁ := ginibreRingCanonicalComplement d u
    let H := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
      Q₁ V₁ V₁ T (Matrix.diagonal (fun i : J[l] × F[k] ↦ -δ i.1))
    let E (i : J[l]) := V₁ᴴ * ginibreRingAmplitudeBlock i * V₁
    let C (i : J[l]) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q₁ V₁
    let F₁ (X : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k]) :=
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) H z₀ (fun i j ↦ z₀ j-δ i)
        E C ginibreRingOrdinaryWeight p (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)
    have hDensity : schurFlagRingSpatialConstraintDensity d q σ Q T = D₀*ENNReal.ofReal s :=
      schurFlagRingSpatialConstraintDensity_microscopic_eq_centered d u ξ v a hMass hPivot
    have hRaw : (∫ X, ∫ Y, F₁ X Y ∂μ ∂ν) = z := by
      unfold z
      apply integral_congr_ae
      refine Eventually.of_forall fun X ↦ integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
      exact (crossoverSpatialCanonicalRawPolarPin_eq_microscopic d u ξ v a X Y).symm
    have h := crossoverSpatialFiniteHaarResponse_eq_polar d q hW δ u z₀ (c • v) hMass hPivot
    have hEq : F₀ = schurFlagRingSpatialConstraintDensity d q σ Q T *
        ENNReal.ofReal (∫ X, ∫ Y, F₁ X Y ∂μ ∂ν).re := by
      dsimp only at h
      simpa only [NNReal.coe_natCast] using h
    rw [hEq,hDensity,hRaw]
  rw [hF]
  by_cases hD₀ : D₀ = 0
  · simp only [hD₀,zero_mul,mul_zero]
  have h := integral_crossoverSpatialCanonicalGramPinWeight_eq_polar W hWp G ξ B a (hInt hD₀)
  dsimp only at h
  have hCoeff : (K.toReal:ℂ)*((s:ℂ)/(ginibreTangentFourierDeterminant l 0:ℂ)^
      Fintype.card (F[k] × F[k])) = ((K.toReal/D*s:ℝ):ℂ) := by
    simp only [Fintype.card_prod,Fintype.card_fin,D,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow] <;> ring
  change _ = ((K.toReal:ℂ)*((s:ℂ)/(ginibreTangentFourierDeterminant l 0:ℂ)^
    Fintype.card (F[k] × F[k]))) * z at h
  rw [hCoeff] at h
  have hRe := congrArg (fun w : ℂ ↦ ENNReal.ofReal w.re) h
  have hD : 0 < D := pow_pos (ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l) _
  have hK : 0 ≤ K.toReal/D := div_nonneg ENNReal.toReal_nonneg hD.le
  have hs : 0 ≤ s := Real.exp_nonneg _
  change crossoverSpatialGramDividedResponse k l W ξ a (G,v) =
    ENNReal.ofReal (((K.toReal/D*s:ℝ):ℂ)*z).re at hRe
  rw [Complex.re_ofReal_mul,ENNReal.ofReal_mul (mul_nonneg hK hs),ENNReal.ofReal_mul hK] at hRe
  rw [hRe]
  change ENNReal.ofReal (K.toReal/D) * (D₀ * ENNReal.ofReal s * ENNReal.ofReal z.re) =
    D₀ * (ENNReal.ofReal (K.toReal/D) * ENNReal.ofReal s * ENNReal.ofReal z.re)
  ac_rfl

end NHBandPoisson
