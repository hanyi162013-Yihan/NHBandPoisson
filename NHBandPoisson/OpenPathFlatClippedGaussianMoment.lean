module

public import NHBandPoisson.OpenPathFlatGaussianInnovation
public import NHBandPoisson.OpenPathFlatGaussianCubeTail
public import NHBandPoisson.GaussianProductLipschitzMoment

/-! Clipped coordinate moments and centered exponential moments for
the exact open Gaussian with unit width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

theorem abs_min_abs_sub_min_abs_le (R u v : ℝ) :
    |min |u| R - min |v| R| ≤ |u - v| := by
  have h := abs_min_sub_min_le_max |u| R |v| R
  simp only [sub_self, abs_zero] at h
  rw [max_eq_left (abs_nonneg (|u| - |v|))] at h
  exact h.trans (abs_abs_sub_abs_le_abs_sub u v)

theorem abs_min_abs_cube_sub_min_abs_cube_le {R : ℝ} (hR : 0 ≤ R) (u v : ℝ) :
    |(min |u| R) ^ 3 - (min |v| R) ^ 3| ≤ 3 * R ^ 2 * |u - v| := by
  let a := min |u| R
  let b := min |v| R
  have ha : 0 ≤ a := le_min (abs_nonneg _) hR
  have hb : 0 ≤ b := le_min (abs_nonneg _) hR
  have ha' : a ≤ R := min_le_right _ _
  have hb' : b ≤ R := min_le_right _ _
  have h₁ := pow_le_pow_left₀ ha ha' 2
  have h₂ := pow_le_pow_left₀ hb hb' 2
  have h₃ : a * b ≤ R ^ 2 := by rw [pow_two]; exact mul_le_mul ha' hb' hb hR
  change |a ^ 3 - b ^ 3| ≤ _
  have hNonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg ha hb)) (sq_nonneg _)
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul,
    abs_of_nonneg hNonneg]
  calc
    _ ≤ |u - v| * (3 * R ^ 2) := mul_le_mul (abs_min_abs_sub_min_abs_le R u v)
      (by linarith only [h₁, h₂, h₃]) hNonneg (abs_nonneg _)
    _ = _ := by ring

theorem integral_openPathFlat_clippedAbs_pow_le {q R : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hR : 0 ≤ R)
    {n : ℕ} (i : Fin (n + 1)) (j : ℕ) :
    (∫ x, (min |x i| R) ^ j ∂((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) ≤
      2 * (j.factorial : ℝ) * Real.exp (1 / (2 * (2 * (1 - q) / 9))) := by
  let X := Fin (n + 1) → ℝ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let μ := openPathFlatQuadraticIncrementLaw q 1 n
  let a := 2 * (1 - q) / 9
  let F (x : E) := (min |x i| R) ^ j
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  let _ : IsProbabilityMeasure μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  have hMeas : Measurable (fun x : X ↦ (min |x i| R) ^ j) := by fun_prop
  change (∫ x, (min |x i| R) ^ j ∂μ.map (MeasurableEquiv.toLp 2 X).symm) ≤ _
  rw [integral_map (MeasurableEquiv.toLp 2 X).symm.measurable.aemeasurable hMeas.aestronglyMeasurable]
  change (∫ x, F x ∂μ) ≤ _
  have hFB (x : E) : |F x| ≤ R ^ j := by
    unfold F
    have hM : 0 ≤ min |x i| R := le_min (abs_nonneg _) hR
    rw [abs_of_nonneg (pow_nonneg hM _)]
    exact pow_le_pow_left₀ hM (min_le_right _ _) j
  have hF : Integrable F μ :=
    integrable_of_measurable_abs_le (hMeas.comp (MeasurableEquiv.toLp 2 X).symm.measurable) hFB
  have hG := hasSubgaussianMGF_openPathFlatCoordinate hq hq' zero_lt_one i
  have hP : Integrable (fun x : E ↦ Real.exp (x i)) μ := by
    simpa only [one_mul] using hG.integrable_exp_mul 1
  have hN : Integrable (fun x : E ↦ Real.exp (-x i)) μ := by
    simpa only [neg_mul, one_mul] using hG.integrable_exp_mul (-1)
  have hNN : (0 : ℝ) ≤ 1 / (1 * a) := by positivity
  have hMGF (s : ℝ) : (∫ x : E, Real.exp (s * x i) ∂μ) ≤ Real.exp (s ^ 2 / (2 * a)) := by
    have h := hG.mgf_le s
    change (∫ x : E, Real.exp (s * x i) ∂μ) ≤ Real.exp ((((1 / (1 * a) : ℝ).toNNReal : ℝ)) * s ^ 2 / 2) at h
    rw [Real.coe_toNNReal _ hNN, one_mul] at h
    exact h.trans_eq (by congr 1; field_simp [ha.ne'])
  have hPos : (∫ x : E, Real.exp (x i) ∂μ) ≤ Real.exp (1 / (2 * a)) := by
    simpa only [one_mul, one_pow] using hMGF 1
  have hNeg : (∫ x : E, Real.exp (-x i) ∂μ) ≤ Real.exp (1 / (2 * a)) := by
    simpa only [neg_mul, one_mul, neg_sq, one_pow] using hMGF (-1)
  have hPoint (x : E) : F x ≤ (j.factorial : ℝ) * (Real.exp (x i) + Real.exp (-x i)) := by
    have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h := (div_le_iff₀ hj).mp (Real.pow_div_factorial_le_exp (x := |x i|) (abs_nonneg (x i)) j)
    have hExp : Real.exp |x i| ≤ Real.exp (x i) + Real.exp (-x i) := by
      rcases le_total 0 (x i) with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hx]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact (pow_le_pow_left₀ (le_min (abs_nonneg _) hR) (min_le_left _ _) j).trans
      ((h.trans (mul_le_mul_of_nonneg_right hExp hj.le)).trans_eq (mul_comm _ _))
  calc
    _ ≤ ∫ x : E, (j.factorial : ℝ) * (Real.exp (x i) + Real.exp (-x i)) ∂μ :=
      integral_mono hF ((hP.add hN).const_mul _) hPoint
    _ = (j.factorial : ℝ) * ((∫ x : E, Real.exp (x i) ∂μ) + ∫ x : E, Real.exp (-x i) ∂μ) := by
      rw [integral_const_mul, integral_add hP hN]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem exists_integral_exp_centered_openPathFlat_lipschitz_le {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ (n : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ} {L B : ℝ} (_hL : 0 ≤ L)
      (_hf : Measurable f) (_hB : ∀ x, |f x| ≤ B)
      (_hLip : ∀ x y, |f x - f y| ≤ L * ∑ i, |x i - y i|) (t : ℝ),
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * t ^ 2 * (L * K) ^ 2) := by
  obtain ⟨K, hK, hT⟩ := exists_openPathFlatQuadraticIncrementLaw_iid_map hq hq'
  refine ⟨K, hK, ?_⟩
  intro n f L B hL hf hB hLip t μ
  obtain ⟨T, hM, hEq, hNorm⟩ := hT n
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
  have hQ : μ = ν.map T := hEq
  rw [hQ, integral_map hM.aemeasurable hf.aestronglyMeasurable]
  let m := ∫ y, f (T y) ∂ν
  have hE : Measurable (fun x ↦ Real.exp (t * (f x - m))) := ((hf.sub_const m).const_mul t).exp
  rw [integral_map hM.aemeasurable hE.aestronglyMeasurable]
  exact integral_exp_centered_gaussian_product_lipschitz_le (n + 1) (mul_nonneg hL hK.le)
    (hf.comp hM) (fun x ↦ hB (T x))
    (fun x y ↦ (hLip (T x) (T y)).trans ((mul_le_mul_of_nonneg_left (hNorm x y) hL).trans_eq (by ring)))

end NHBandPoisson
