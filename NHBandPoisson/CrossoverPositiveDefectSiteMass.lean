module

public import NHBandPoisson.CrossoverPositiveDefectSiteCost
public import NHBandPoisson.GinibreConePairMassStirling
public import NHBandPoisson.GinibreFrameHaarPath

/-! A separated positive-frame site has the correct Gaussian-scale
mass under triangular Haar coordinates, by the cone beta integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem ofReal_exp_neg_three_mul_frameMassPairJensenGap_eq (w : ℕ)
    {A : M} (hA : A.PosDef) :
    ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*frameMassPairJensenGap A)) =
      hermitianConePairWeight w 1 A := by
  let B := hermitianConePairAverage (1:M) A
  have hApos : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hBpos : 0 < B.det.re :=
    (Complex.pos_iff.mp (hermitianConePairAverage_posDef Matrix.PosDef.one hA).det_pos).1
  change ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*(Real.log B.det.re-(2/3)*Real.log A.det.re))) =
    ENNReal.ofReal (((1:M).det.re*A.det.re^2/B.det.re^3)^w)
  rw [Matrix.det_one,Complex.one_re,one_mul,← Real.exp_log
    (pow_pos (div_pos (pow_pos hApos 2) (pow_pos hBpos 3)) w)]
  apply congrArg (ENNReal.ofReal ∘ Real.exp)
  rw [Real.log_pow, Real.log_div (pow_ne_zero _ hApos.ne') (pow_ne_zero _ hBpos.ne'),
    Real.log_pow,Real.log_pow]
  push_cast
  ring

set_option maxHeartbeats 650000 in
theorem lintegral_crossoverPositiveDefectSiteCost_eq (w : ℕ) :
    (∫⁻ x : X, ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*crossoverPositiveDefectSiteCost x))
      ∂ginibreFrameHaarCoordinateMeasure (k+1)) = ginibreConePairMass (k+1) w := by
  let f (z : X) := hermitianConePairWeight w (1:M) (hermitianMatrixOfCoordinates z)
  let A := hermitianMatrixOfCoordinates (n := k+1)
  let B (z : X) := hermitianConePairAverage (1:M) (A z)
  have hA : Continuous A := continuous_hermitianMatrixOfCoordinates (k+1)
  have hB : Continuous B := by
    unfold B hermitianConePairAverage
    exact ((continuous_const : Continuous (fun _ : X ↦ (1:M))).add
      (hA.const_smul (2:ℂ))).const_smul (1/3:ℂ)
  have hAd : Measurable (fun z : X ↦ (A z).det.re) :=
    (Complex.continuous_re.comp hA.matrix_det).measurable
  have hBd : Measurable (fun z : X ↦ (B z).det.re) :=
    (Complex.continuous_re.comp hB.matrix_det).measurable
  have hf : Measurable f := by
    change Measurable (fun z : X ↦ ENNReal.ofReal (((1:M).det.re * (A z).det.re^2 / (B z).det.re^3)^w))
    simp only [Matrix.det_one,Complex.one_re,one_mul]
    exact (((hAd.pow_const 2).div (hBd.pow_const 3)).pow_const w).ennreal_ofReal
  have hMP : MeasurePreserving (ginibreFrameGramCoordinates (k := k+1))
      (ginibreFrameHaarCoordinateMeasure (k+1)) (hermitianConeMeasure (k+1)) :=
    ⟨measurable_ginibreFrameGramCoordinates,map_ginibreFrameGramCoordinates_haar⟩
  let g (x : X) := ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*crossoverPositiveDefectSiteCost x))
  have h (x : X) : g x = f (ginibreFrameGramCoordinates x) := by
    have hG : hermitianMatrixOfCoordinates (ginibreFrameGramCoordinates x) =
        crossoverFrameLeftGram x :=
      hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates x
    exact (ofReal_exp_neg_three_mul_frameMassPairJensenGap_eq w
      (posDef_crossoverFrameLeftGram x)).trans
        (congrArg (hermitianConePairWeight w (1:M)) hG).symm
  calc
    _ = ∫⁻ x : X, f (ginibreFrameGramCoordinates x) ∂ginibreFrameHaarCoordinateMeasure (k+1) :=
      lintegral_congr h
    _ = _ := hMP.lintegral_comp hf

set_option maxHeartbeats 1700000 in
theorem exists_lintegral_crossoverPositiveDefectSiteCost_le (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℝ in atTop,
      (∫⁻ x : HermitianMatrixCoordinates (k+1), ENNReal.ofReal (Real.exp (-a*W*crossoverPositiveDefectSiteCost x))
        ∂ginibreFrameHaarCoordinateMeasure (k+1)) ≤
        ENNReal.ofReal (C * W ^ (-((k+1:ℝ)^2/2))) := by
  let b := a/6
  let d := -((k+1:ℝ)^2/2)
  let B := Real.exp (ginibreConePairLogConstant (k+1) + 15*(k+1:ℝ)*((k+1:ℝ)^2+1))
  let C := B * b^d
  have hb : 0 < b := div_pos ha (by norm_num)
  have hd : d ≤ 0 := neg_nonpos.mpr (by positivity)
  have hB : 0 < B := Real.exp_pos _
  refine ⟨C,mul_pos hB (Real.rpow_pos_of_pos hb _),?_⟩
  filter_upwards [eventually_ge_atTop ((2*(k+1:ℝ)+2)/b)] with W hW
  have hW₀ : 2*(k+1:ℝ)+2 ≤ b*W := by
    rw [mul_comm b W]
    exact (div_le_iff₀ hb).mp hW
  have hWp : 0 < W := pos_of_mul_pos_right (by linarith only [hW₀,Nat.cast_nonneg (α := ℝ) k]) hb.le
  let w := ⌊a*W/3⌋₊
  have hFloor : (w:ℝ) ≤ a*W/3 := Nat.floor_le (by positivity)
  have hLow : b*W ≤ (w:ℝ) := by
    have h := Nat.lt_floor_add_one (a*W/3)
    change a*W/3 < (w:ℝ)+1 at h
    dsimp only [b] at hW₀ ⊢
    linarith only [h,hW₀,Nat.cast_nonneg (α := ℝ) k]
  have hw : 2*(k+1) ≤ w := by
    exact_mod_cast (show (2*(k+1):ℝ) ≤ w by linarith only [hLow,hW₀])
  have hw' : k+1 < w := by omega
  calc
    _ ≤ ∫⁻ x : HermitianMatrixCoordinates (k+1),
          ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*crossoverPositiveDefectSiteCost x))
          ∂ginibreFrameHaarCoordinateMeasure (k+1) := by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith only [hFloor]) (crossoverPositiveDefectSiteCost_nonneg x)))
    _ = ginibreConePairMass (k+1) w := lintegral_crossoverPositiveDefectSiteCost_eq w
    _ ≤ ENNReal.ofReal (B * (w:ℝ)^d) := by
      simpa only [B,d,Nat.cast_add,Nat.cast_one] using ginibreConePairMass_le_gaussian_scale hw' hw
    _ ≤ ENNReal.ofReal (C * W^d) := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hb hWp) hLow hd) hB.le).trans_eq ?_
      rw [Real.mul_rpow hb.le hWp.le,mul_assoc]

end NHBandPoisson
