module

public import NHBandPoisson.QuadraticRingIncrementDensity
public import NHBandPoisson.NormalizedPositiveDensityLimit

/-! Comparing the exact quadratic Gaussian law with its zero-energy version. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem abs_quadraticRingEnergy_sub_zero_le {q : ℝ} (hq : 0 ≤ q)
    {ℓ : ℕ} (y : Fin ℓ → ℝ) :
    |quadraticRingEnergy q y - quadraticRingEnergy 0 y| ≤ 3 * q * quadraticRingEnergy 0 y := by
  let S := ∑ i, y i ^ 2
  let D := ∑ i, (y i - y ((finRotate ℓ).symm i)) ^ 2
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : D ≤ 4 * S := by
    have he (i : Fin ℓ) :
        (y i - y ((finRotate ℓ).symm i)) ^ 2 ≤ 2 * (y i ^ 2 + (y ((finRotate ℓ).symm i)) ^ 2) := by
      nlinarith only [sq_nonneg (y i + y ((finRotate ℓ).symm i))]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      (finRotate ℓ).symm.sum_comp (fun i ↦ y i ^ 2)] at h
    exact h.trans_eq (by unfold S; ring)
  have hqD₀ := mul_nonneg hq hD₀
  have hqD := mul_le_mul_of_nonneg_left hD hq
  have h0 : S / 9 ≤ quadraticRingEnergy 0 y := by
    rw [quadraticRingEnergy_eq]
    change S / 9 ≤ (1 - 0) / 3 * S + (2 * 0 - 1) / 18 * D
    linarith only [hD]
  have hq0 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 3 * q)
  have he : quadraticRingEnergy q y - quadraticRingEnergy 0 y = -(q / 3) * S + (q / 9) * D := by
    rw [quadraticRingEnergy_eq, quadraticRingEnergy_eq]
    change ((1 - q) / 3 * S + (2 * q - 1) / 18 * D) -
      ((1 - 0) / 3 * S + (2 * 0 - 1) / 18 * D) = _
    ring
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith only [hq0, hqD₀, hqD]

theorem quadraticRingEnergy_smul {ℓ : ℕ} (q a : ℝ) (y : Fin ℓ → ℝ) :
    quadraticRingEnergy q (a • y) = a ^ 2 * quadraticRingEnergy q y := by
  rw [quadraticRingEnergy_eq, quadraticRingEnergy_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum]
  ring

private def quadraticRingRealWeight {ℓ : ℕ} (q W : ℝ) (y : RingIncrements ℓ) : ℝ :=
  Real.exp (-W * quadraticRingEnergy q y.val)

private theorem measurable_quadraticRingRealWeight (q W : ℝ) (ℓ : ℕ) :
    Measurable (quadraticRingRealWeight (ℓ := ℓ) q W) := by
  have h := ENNReal.measurable_toReal.comp (measurable_quadraticRingIncrementWeight q W ℓ)
  unfold quadraticRingRealWeight
  simpa only [Function.comp_def, quadraticRingIncrementWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

private theorem exists_quadraticRingGaussianIncrementLaw_eq_normalized {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (k : ℕ) :
    ∃ hI : Integrable (quadraticRingRealWeight q W) (pinnedIncrementMeasure k),
      quadraticRingGaussianIncrementLaw q W k =
        normalizedPositiveDensityLaw (pinnedIncrementMeasure k) (quadraticRingRealWeight q W)
          (measurable_quadraticRingRealWeight q W (k + 1)) hI (fun _ ↦ Real.exp_pos _) := by
  let α := pinnedIncrementMeasure k
  let f := quadraticRingRealWeight (ℓ := k + 1) q W
  let P := quadraticRingGaussianIncrementLaw q W k
  let δ := 1 - q
  obtain ⟨c, hc, hct, hP⟩ := exists_quadraticRingGaussianIncrementLaw_eq_density hq
    (sub_pos.mpr hq') (sub_le_self 1 hq) (show q ≤ 1 - δ by unfold δ; linarith) hW k
  have hf : Measurable f := measurable_quadraticRingRealWeight q W _
  change (P : Measure (RingIncrements (k + 1))) = c • α.withDensity (fun x ↦ ENNReal.ofReal (f x)) at hP
  have h := congrArg (fun μ : Measure (RingIncrements (k + 1)) ↦ μ univ) hP
  rw [measure_univ, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hFin : (∫⁻ x, ENNReal.ofReal (f x) ∂α) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top hc] at h
    exact ENNReal.one_ne_top h
  have hI : Integrable f α :=
    (integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable hFin).congr
      (ae_of_all _ fun _ ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  let Z := ∫ x, f x ∂α
  have hZ : 0 < Z := integral_pos_of_measurable_pos _ hf hI (fun _ ↦ Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at h
  have hr : 1 = c.toReal * Z := by
    have h' := congrArg ENNReal.toReal h
    change (1 : ℝ≥0∞).toReal = (c * ENNReal.ofReal Z).toReal at h'
    simpa only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ.le] using h'
  have hcZ : c = ENNReal.ofReal Z⁻¹ := by
    have hE : c.toReal = Z⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hZ.ne').mpr hr.symm
    rw [← hE, ENNReal.ofReal_toReal hct]
  refine ⟨hI, ProbabilityMeasure.toMeasure_injective ?_⟩
  change (P : Measure (RingIncrements (k + 1))) = α.withDensity (fun x ↦ ENNReal.ofReal (f x / Z))
  rw [hP, hcZ, ← withDensity_smul _ hf.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (f x) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), div_eq_inv_mul]

theorem tvDist_quadraticRingGaussianIncrementLaw_zero_le {q W : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 6) (hW : 0 < W) (k : ℕ) :
    tvDist (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
      (quadraticRingGaussianIncrementLaw 0 W k : Measure (RingIncrements (k + 1))) ≤
        2 * (Real.exp (3 * q * (k : ℝ)) - 1) := by
  let μ := pinnedIncrementMeasure k
  let f := quadraticRingRealWeight (ℓ := k + 1) q W
  let g := quadraticRingRealWeight (ℓ := k + 1) 0 W
  let a := 1 - 3 * q
  let b := Real.sqrt a
  let H := quadraticRingRealWeight (ℓ := k + 1) 0 (a * W)
  let Z := ∫ x, g x ∂μ
  have ha₀ : (1 / 2 : ℝ) ≤ a := by unfold a; linarith only [hq']
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha₀
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  obtain ⟨hfI, hF⟩ := exists_quadraticRingGaussianIncrementLaw_eq_normalized hq (by linarith only [hq']) hW k
  obtain ⟨hgI, hG⟩ := exists_quadraticRingGaussianIncrementLaw_eq_normalized (le_rfl : (0 : ℝ) ≤ 0)
    zero_lt_one hW k
  obtain ⟨hHI, _⟩ := exists_quadraticRingGaussianIncrementLaw_eq_normalized (le_rfl : (0 : ℝ) ≤ 0)
    zero_lt_one (mul_pos ha hW) k
  have hf : Measurable f := measurable_quadraticRingRealWeight q W _
  have hg : Measurable g := measurable_quadraticRingRealWeight 0 W _
  have hZ : 0 < Z := integral_pos_of_measurable_pos _ hg hgI (fun _ ↦ Real.exp_pos _)
  have hDiff (x : RingIncrements (k + 1)) : |f x - g x| ≤ H x - g x := by
    have h := abs_quadraticRingEnergy_sub_zero_le hq x.val
    have hExp : |(-W * quadraticRingEnergy q x.val) - (-W * quadraticRingEnergy 0 x.val)| ≤
        W * (3 * q * quadraticRingEnergy 0 x.val) := by
      rw [← mul_sub, abs_mul, abs_neg, abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left h hW.le
    refine (abs_exp_sub_exp_le_of_abs_sub_le hExp).trans_eq ?_
    rw [sub_mul, one_mul, ← Real.exp_add]
    unfold H g quadraticRingRealWeight a
    congr 2
    ring
  have hInt : (∫ x, |f x - g x| ∂μ) ≤ (∫ x, H x ∂μ) - Z :=
    (integral_mono (hfI.sub hgI).abs (hHI.sub hgI) hDiff).trans_eq (integral_sub hHI hgI)
  have hHe (x : RingIncrements (k + 1)) : H x = g (b • x) := by
    unfold H g quadraticRingRealWeight
    rw [show (b • x : RingIncrements (k + 1)).val = b • x.val from rfl, quadraticRingEnergy_smul,
      Real.sq_sqrt ha.le]
    congr 1
    ring
  have hDim : Module.finrank ℝ (RingIncrements (k + 1)) = k := by
    rw [← (pinnedIncrementEquiv k).toLinearEquiv.finrank_eq]
    simp
  have hZ' : (∫ x, H x ∂μ) = (b ^ k)⁻¹ * Z := by
    simp_rw [hHe]
    rw [Measure.integral_comp_smul_of_nonneg μ g b (hR := hb.le), hDim, smul_eq_mul]
  have hLog : -Real.log b ≤ 3 * q := by
    have h := Real.one_sub_inv_le_log_of_pos ha
    have ht : a⁻¹ - 1 ≤ 6 * q := by
      rw [inv_eq_one_div, div_sub_one ha.ne']
      have hQ : (1 - a) / a ≤ (1 - a) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by unfold a; linarith only [hq]) (by norm_num) ha₀
      exact hQ.trans_eq (by unfold a; ring)
    unfold b
    rw [Real.log_sqrt ha.le]
    linarith only [h, ht]
  have hbP : (b ^ k)⁻¹ ≤ Real.exp (3 * q * (k : ℝ)) := by
    rw [← Real.exp_log hb, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    calc
      _ = (k : ℝ) * -Real.log b := by ring
      _ ≤ (k : ℝ) * (3 * q) := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg k)
      _ = _ := by ring
  rw [hF, hG]
  refine (tvDist_normalizedPositiveDensityLaw_le μ hf hg hfI hgI (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)).trans ?_
  calc
    _ ≤ 2 * ((∫ x, H x ∂μ) - Z) / Z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (by norm_num)) hZ.le
    _ = 2 * ((b ^ k)⁻¹ - 1) := by rw [hZ']; field_simp [hZ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hbP _) (by norm_num)

end NHBandPoisson
