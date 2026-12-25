module

public import NHBandPoisson.IncrementMeasure
public import NHBandPoisson.DiagonalDensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The reference Gibbs partition function is finite when energy dominates the log slopes. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-(a * |t|))) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * |t|))) (Set.Ioi 0) := by
    apply (integrableOn_congr_fun _ measurableSet_Ioi).2
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
    intro t ht
    simp only [abs_of_pos (show 0 < t from ht), neg_mul]
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * |t|))) (Set.Iic 0) := by
    apply (integrableOn_congr_fun _ measurableSet_Iic).2
      (integrableOn_exp_mul_Iic ha 0)
    intro t ht
    simp only [abs_of_nonpos (show t ≤ 0 from ht), mul_neg, neg_neg]
  have h := integrableOn_union.mpr ⟨hneg, hpos⟩
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at h

theorem lintegral_exp_neg_abs_sum_ne_top (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x : Fin k → ℝ, ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|)))) ≠ ∞ := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(a * |t|)))
  have hf : Measurable f := by unfold f; fun_prop
  have hlim : (∫⁻ t, f t) ≠ ∞ := by
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs ha)
      (ae_of_all _ (fun t ↦ (Real.exp_pos _).le))]
    exact ENNReal.ofReal_ne_top
  have he (x : Fin k → ℝ) :
      ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|))) = ∏ i, f (x i) := by
    rw [← neg_mul, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
    simp only [f, neg_mul]
  simp_rw [he, lintegral_pi_prod (fun _ : Fin k ↦ f) (fun _ ↦ hf)]
  exact (ENNReal.prod_lt_top (fun _ _ ↦ hlim.lt_top)).ne

private theorem sum_abs_logProfile_le (k : ℕ) (x : Fin k → ℝ) :
    ∑ i, |x i| ≤ (k + 1 : ℝ) * ∑ j, |(pinnedIncrementEquiv k x).val j| := by
  let y := pinnedIncrementEquiv k x
  let Y := ∑ j, |y.val j|
  have hY : 0 ≤ Y := Finset.sum_nonneg fun j _ ↦ abs_nonneg (y.val j)
  have hi (i : Fin k) : |x i| ≤ Y := by
    have hs : (∑ j ∈ prefixBonds i.succ, y.val j) = x i := by
      rw [pinnedIncrementEquiv_val, sum_prefixBonds_logMassIncrements]
      simp
    rw [← hs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _))
  calc
    _ ≤ ∑ _i : Fin k, Y := Finset.sum_le_sum fun i _ ↦ hi i
    _ = (k : ℝ) * Y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hY

/-- A log-slope bound and the ring energy's linear lower bound imply a finite
reference partition function. -/
theorem gibbsWeight_lintegral_ne_top (k : ℕ) {q W L : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hW : 0 ≤ W) (hgap : L < W / 2)
    {H : RingIncrements (k + 1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|) :
    (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞ := by
  let K := W * ((k + 1 : ℕ) : ℝ) * (Real.log 3 + 1) + H 0
  let a := (W / 2 - L) / (k + 1 : ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hgap) (by positivity)
  rw [lintegral_pinnedIncrementMeasure (measurable_gibbsWeight q W hH)]
  have hupper (x : Fin k → ℝ) : gibbsWeight q W H (pinnedIncrementEquiv k x) ≤
      ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|))) := by
    let y := pinnedIncrementEquiv k x
    let Y := ∑ j, |y.val j|
    have hLip' : H y ≤ H 0 + L * Y := by
      have h := hLip y 0
      simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero] at h
      linarith only [h]
    have hE := mul_le_mul_of_nonneg_left (periodicEnergy_lower hq₀ hq₁ y.val) hW
    have hs := sum_abs_logProfile_le k x
    have hscale : a * (∑ i, |x i|) ≤ (W / 2 - L) * Y := by
      refine (mul_le_mul_of_nonneg_left hs ha.le).trans_eq ?_
      change a * ((k + 1 : ℝ) * Y) = _
      rw [← mul_assoc, show a * (k + 1 : ℝ) = W / 2 - L from
        div_mul_cancel₀ _ (by positivity : (k + 1 : ℝ) ≠ 0)]
    change ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y)) ≤ _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold K
    change W * (Y / 2 - ((k + 1 : ℕ) : ℝ) * (Real.log 3 + 1)) ≤
      W * periodicEnergy q y.val at hE
    linarith only [hE, hLip', hscale]
  have hm : Measurable (fun x : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|)))) := by fun_prop
  refine ((lintegral_mono hupper).trans_lt ?_).ne
  rw [lintegral_const_mul _ hm]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_neg_abs_sum_ne_top k ha)).lt_top

end NHBandPoisson
