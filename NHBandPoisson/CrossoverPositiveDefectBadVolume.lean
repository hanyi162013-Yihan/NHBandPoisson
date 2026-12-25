module

public import NHBandPoisson.CrossoverPositiveDefectSiteMass
public import NHBandPoisson.CrossoverPositiveDefectSectorIntegral

/-! The integrated defects can replace independent Gaussian sites at
a fixed cost per defect. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "K" => GinibreHermitianComponent (k+1)

theorem lintegral_crossoverPositiveDefectBadWeight_eq_pow
    (D : Finset (Fin (n+1))) (δ W : ℝ) :
    (∫⁻ y, crossoverPositiveDefectBadWeight (k := k) D δ W y) =
      (∫⁻ x : X, ENNReal.ofReal (Real.exp (-(δ/4)*W*crossoverPositiveDefectSiteCost x))
        ∂ginibreFrameHaarCoordinateMeasure (k+1))^(D.erase (Fin.last n)).card := by
  let B := D.erase (Fin.last n)
  let G (x : X) := ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x -
    (δ/4)*W*crossoverPositiveDefectSiteCost x))
  have hG : Measurable G := (Real.continuous_exp.measurable.comp
    (continuous_ginibreFrameHaarLogDensity.measurable.sub
      ((measurable_crossoverPositiveDefectSiteCost k).const_mul _))).ennreal_ofReal
  have hEq (y : B → X) : crossoverPositiveDefectBadWeight D δ W y = ∏ i : B, G (y i) := by
    unfold crossoverPositiveDefectBadWeight G
    rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  simp_rw [hEq]
  rw [lintegral_pi_prod (fun _ : B ↦ G) (fun _ ↦ hG),Finset.prod_const,Finset.card_univ,
    show Fintype.card B = B.card from Fintype.card_coe B]
  congr 1
  have hH : Measurable (fun x : X ↦ ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))) :=
    (Real.continuous_exp.measurable.comp continuous_ginibreFrameHaarLogDensity.measurable).ennreal_ofReal
  have hf : Measurable (fun x : X ↦
      ENNReal.ofReal (Real.exp (-(δ/4)*W*crossoverPositiveDefectSiteCost x))) :=
    (Real.continuous_exp.measurable.comp ((measurable_crossoverPositiveDefectSiteCost k).const_mul _)).ennreal_ofReal
  rw [ginibreFrameHaarCoordinateMeasure,lintegral_withDensity_eq_lintegral_mul _ hH hf]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x -
      (δ/4)*W*crossoverPositiveDefectSiteCost x)) =
    ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x)) *
      ENNReal.ofReal (Real.exp (-(δ/4)*W*crossoverPositiveDefectSiteCost x))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 2300000 in
theorem exists_lintegral_crossoverPositiveDefectBadWeight_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ W : ℝ in atTop, ∀ (n : ℕ) (D : Finset (Fin (n+1))),
      (∫⁻ y, crossoverPositiveDefectBadWeight (k := k) D δ W y) ≤
        (ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt (Real.pi/W)))^Fintype.card
          (GinibreHermitianComponent (k+1)))^(D.erase (Fin.last n)).card := by
  obtain ⟨C,hC,hBound⟩ := exists_lintegral_crossoverPositiveDefectSiteCost_le k (show 0 < δ/4 by positivity)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (1:ℝ)] with W hw hW n D
  let d := Fintype.card (GinibreHermitianComponent (k+1))
  have hd : d = (k+1)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_congr (ginibreHermitianRealIndex (k+1))
  have hd' : (d:ℝ) = (k+1:ℝ)^2 := by exact_mod_cast hd
  have hpW : 0 < W := zero_lt_one.trans_le hW
  have hScale : W ^ (-((k+1:ℝ)^2/2)) = (Real.sqrt (W⁻¹))^d := by
    rw [← hd',Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (inv_nonneg.mpr hpW.le),
      Real.inv_rpow hpW.le,← Real.rpow_neg hpW.le]
    congr 1
    ring
  have hRoot : Real.sqrt (W⁻¹) ≤ Real.sqrt (Real.pi/W) := by
    apply Real.sqrt_le_sqrt
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hpW.le
  have hBound' : (∫⁻ x : HermitianMatrixCoordinates (k+1),
        ENNReal.ofReal (Real.exp (-(δ/4)*W*crossoverPositiveDefectSiteCost x))
          ∂ginibreFrameHaarCoordinateMeasure (k+1)) ≤
      ENNReal.ofReal (max 1 C)*(ENNReal.ofReal (Real.sqrt (Real.pi/W)))^d := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hScale]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot _)
      (by positivity) (hC.le.trans (le_max_right _ _))
  rw [lintegral_crossoverPositiveDefectBadWeight_eq_pow]
  exact pow_le_pow_left' hBound' _

end NHBandPoisson
