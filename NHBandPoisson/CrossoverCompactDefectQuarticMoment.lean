module

public import NHBandPoisson.CrossoverCompactDefectSectorPrecision
public import NHBandPoisson.CrossoverSourcePositiveDefectQuartic
public import NHBandPoisson.CrossoverGaussianWeightedVolume

/-! The angular quartic on a regular run is controlled by the
coordinatewise clipped quartic under the completed Gaussian law. -/

@[expose] public noncomputable section

open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "V[" k "]" => F[k] × F[k] → ℝ

set_option maxHeartbeats 1600000 in
theorem ginibreMatrixOperatorNorm_crossoverCompactFrobenius_quartic_le (k : ℕ) (x : V[k]) :
    ginibreMatrixOperatorNorm (crossoverCompactFrobeniusCoordinates (k + 1) x)^4 ≤
      (k + 1 : ℝ)^6 * ∑ p, (x p)^4 := by
  let A := crossoverCompactFrobeniusCoordinates (k + 1) x
  have hNorm := ginibreMatrixOperatorNorm_le_hilbertSchmidt A
  have hNonneg : 0 ≤ ginibreMatrixOperatorNorm A := by rw [ginibreMatrixOperatorNorm_eq]; positivity
  have hHS : 0 ≤ ginibreHilbertSchmidtSq A := ginibreHilbertSchmidtSq_nonneg' A
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (F[k] × F[k]))) (f := fun p => (x p)^2)
  have hSq : (Real.sqrt (ginibreHilbertSchmidtSq A))^4 = (ginibreHilbertSchmidtSq A)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hHS]
  have hCS' : (∑ p, (x p)^2)^2 ≤ (k + 1 : ℝ)^2 * ∑ p, (x p)^4 := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, ← pow_two (k + 1 : ℝ)] using hCS
  calc
    _ ≤ ((k + 1 : ℝ) * Real.sqrt (ginibreHilbertSchmidtSq A))^4 := by
      apply pow_le_pow_left₀ hNonneg (by simpa only [Nat.cast_add, Nat.cast_one] using hNorm) 4
    _ = (k + 1 : ℝ)^4 * (∑ p, (x p)^2)^2 := by
      rw [mul_pow, hSq, ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCS' (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 2300000 in
theorem sum_crossoverCompactDefect_regular_quartic_le {k n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → V[k]) {ε : ℝ}
    (hChart : ∀ i ∉ S, ∀ p, |x i p| ≤ ε) :
    let I := crossoverPositiveRegularEdges S
    let Ξ i := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
    let b (p : Fin n × K[k]) := if p.1 ∈ S then 0 else x p.1 (ginibreHermitianRealIndex (k + 1) p.2)
    (∑ i ∈ I, (ginibreMatrixOperatorNorm (Ξ ((finRotate n).symm i))^4 +
      ginibreMatrixOperatorNorm (Ξ i)^4)) ≤
      2 * (k + 1 : ℝ)^6 * crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 b) := by
  classical
  intro I Ξ b
  let p := (finRotate n).symm
  let T (i : Fin n) := ∑ z : K[k], (b (i,z))^4
  have hT (i : Fin n) : 0 ≤ T i := Finset.sum_nonneg fun _ _ => by positivity
  have hClipped : crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 b) = ∑ i, T i := by
    unfold crossoverSourcePositiveDefectClippedQuartic
    change (∑ z : Fin n × K[k], min ((b z)^4) (ε^2 * (b z)^2)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hi : i ∈ S
    · simp [b, hi]
    · have h := pow_le_pow_left₀ (abs_nonneg _) (hChart i hi (ginibreHermitianRealIndex (k + 1) z)) 2
      rw [sq_abs] at h
      apply min_eq_left
      rw [show b (i,z)^4 = b (i,z)^2 * b (i,z)^2 by ring]
      exact mul_le_mul_of_nonneg_right (by simpa only [b, ite_eq_right hi] using h) (sq_nonneg _)
  have hQ (i : Fin n) (hi : i ∉ S) : ginibreMatrixOperatorNorm (Ξ i)^4 ≤ (k + 1 : ℝ)^6 * T i := by
    have hEq : ∑ z, (x i z)^4 = T i := by
      simpa only [T, b, ite_eq_right hi] using
        (Equiv.sum_comp (ginibreHermitianRealIndex (k + 1)) (fun z => (x i z)^4)).symm
    rw [← hEq]
    exact ginibreMatrixOperatorNorm_crossoverCompactFrobenius_quartic_le k (x i)
  have hMem (i : Fin n) (hi : i ∈ I) : p i ∉ S ∧ i ∉ S := by
    simpa only [I, p, crossoverPositiveRegularEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  calc
    _ ≤ ∑ i ∈ I, ((k + 1 : ℝ)^6 * T (p i) + (k + 1 : ℝ)^6 * T i) :=
      Finset.sum_le_sum fun i hi => add_le_add (hQ _ (hMem i hi).1) (hQ i (hMem i hi).2)
    _ ≤ ∑ i, ((k + 1 : ℝ)^6 * T (p i) + (k + 1 : ℝ)^6 * T i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        add_nonneg (mul_nonneg (by positivity) (hT _)) (mul_nonneg (by positivity) (hT _))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp p T, hClipped]
      ring

set_option maxHeartbeats 3700000 in
theorem exists_lintegral_crossoverCompactDefectGaussianQuadraticQuartic_le (k : ℕ)
    {c B T : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ {n : ℕ} {W ε : ℝ}, W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k 0 c D
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      (∫⁻ x : Fin n × K[k] → ℝ, ENNReal.ofReal (Real.exp
        (-W * (x ⬝ᵥ A *ᵥ x) + B * (∑ p, (x p)^2) + T * W * Q (toLp 2 x)))) ≤
      ENNReal.ofReal (Real.exp (C * ((n : ℝ) / W))) *
        ∫⁻ x : Fin n × K[k] → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) := by
  let a := min ((1 : ℝ) / 9) c
  let b := B / a
  let W₀ := max 1 (2 * b)
  have ha : 0 < a := lt_min (by norm_num) hc
  have hb : 0 ≤ b := div_nonneg hB ha.le
  have hW₀ : 0 < W₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε₀, C₀, hε₀, hC₀, HQ⟩ := exists_integral_exp_crossoverSourcePositiveDefectQuartic_le k
    (by norm_num : (0 : ℝ) < 1) le_rfl hc hc₁ (show 0 ≤ 2 * T by positivity)
  let C := 1 + 4 * C₀ * T + (Fintype.card K[k] : ℝ) * b
  refine ⟨ε₀, C, W₀, hε₀, by unfold C; positivity, hW₀, ?_⟩
  intro n W ε hW' hε hCut D A Q
  have hW : 0 < W := hW₀.trans_le hW'
  have h2b : 2 * b ≤ W := (le_max_right _ _).trans hW'
  let w := W - b
  have hw : 0 < w := by unfold w; linarith only [hW, h2b]
  let t := T * W / w
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hT hW.le) hw.le
  have ht₂ : t ≤ 2 * T := by
    apply (div_le_iff₀ hw).mpr
    change T * W ≤ 2 * T * (W - b)
    nlinarith only [mul_le_mul_of_nonneg_left h2b hT]
  let G (x : EuclideanSpace ℝ (Fin n × K[k])) := ENNReal.ofReal (Real.exp (T * W * Q x))
  have hG : Measurable G := ((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _).exp.ennreal_ofReal
  have hA := posDef_crossoverPositiveDefectPrecision k (q := 0) (δ := 1) le_rfl zero_lt_one le_rfl
    (by norm_num) hc hc₁ D
  have hLower := crossoverPositiveDefectPrecision_lower k (q := 0) (δ := 1)
    le_rfl zero_lt_one le_rfl (by norm_num) hc₁ D
  let f (u : ℝ) (x : Fin n × K[k] → ℝ) := ENNReal.ofReal (Real.exp (-u * (x ⬝ᵥ A *ᵥ x)))
  have hPoint (x : Fin n × K[k] → ℝ) :
      ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x) + B * (∑ p, (x p)^2) + T * W * Q (toLp 2 x))) ≤
        G (toLp 2 x) * f w x := by
    rw [show G (toLp 2 x) = ENNReal.ofReal (Real.exp (T * W * Q (toLp 2 x))) from rfl,
      show f w x = ENNReal.ofReal (Real.exp (-w * (x ⬝ᵥ A *ᵥ x))) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hLower x) hb
    have hba : b * a = B := div_mul_cancel₀ _ ha.ne'
    change b * (a * ∑ p, (x p)^2) ≤ b * (x ⬝ᵥ A *ᵥ x) at h
    rw [← mul_assoc, hba] at h
    unfold w
    nlinarith only [h]
  have hMom := HQ (q := 0) (W := w) (t := t) le_rfl (by norm_num) hw hε hCut ht ht₂ D
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × K[k])) ((2*w)⁻¹ • A⁻¹)
  have htw : t * w = T * W := div_mul_cancel₀ _ hw.ne'
  have hBound : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal (Real.exp (4*C₀*T * ((n : ℝ) / W))) := by
    dsimp only at hMom
    rw [htw] at hMom
    refine ((ofReal_integral_eq_lintegral_ofReal hMom.1 (ae_of_all _ fun _ => Real.exp_nonneg _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hMom.2.trans (Real.exp_le_exp.mpr ?_))))
    have hInv : w⁻¹ ≤ 2 / W := by
      rw [← one_div w, div_le_div_iff₀ hw hW]
      unfold w
      linarith only [h2b]
    calc
      C₀ * t * (n : ℝ) / w ≤ (C₀ * (2*T) * (n : ℝ)) * (2/W) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ hC₀.le) (Nat.cast_nonneg n))
          hInv (inv_nonneg.mpr hw.le) (by positivity)
      _ = _ := by ring
  have hScale : (∫⁻ x, f w x) ≤ ENNReal.ofReal (Real.exp ((Fintype.card K[k] : ℝ) * b * ((n : ℝ)/W))) *
      ∫⁻ x, f W x := by
    have h : b/W ≤ 1/2 := (div_le_iff₀ hW).mpr (by linarith only [h2b])
    have hRescale := lintegral_crossoverGaussianQuadratic_rescale_le hA hW (div_nonneg hb hW.le) h
    dsimp only at hRescale
    rw [show (1-b/W)*W = w by unfold w; field_simp] at hRescale
    change _ ≤ _ * ∫⁻ x, f W x at hRescale
    have hExponent : (Fintype.card (Fin n × K[k]) : ℝ) * (b / W) =
        (Fintype.card K[k] : ℝ) * b * ((n : ℝ) / W) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hExponent] at hRescale
    exact hRescale
  calc
    _ ≤ ∫⁻ x, G (toLp 2 x) * f w x := lintegral_mono hPoint
    _ = (∫⁻ x, G x ∂μ) * ∫⁻ x, f w x := lintegral_crossoverGaussianQuadratic_weighted hA hw G hG
    _ ≤ ENNReal.ofReal (Real.exp (4*C₀*T*((n : ℝ)/W))) *
        (ENNReal.ofReal (Real.exp ((Fintype.card K[k] : ℝ)*b*((n : ℝ)/W))) * ∫⁻ x, f W x) :=
      mul_le_mul' hBound hScale
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      unfold C
      nlinarith only [show 0 ≤ (n : ℝ)/W by positivity]

end NHBandPoisson
