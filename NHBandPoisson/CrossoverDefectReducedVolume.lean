module

public import NHBandPoisson.CrossoverDefectPrecisionSplit

/-! The Gaussian volume on the unaffected scalar coordinates,
with all completed coordinates removed again. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- The unaffected coordinates are extended by zero at the removed sites. -/
def crossoverDefectRetainedVector {n : ℕ} (D : Finset (Fin n))
    (y : {i : Fin n // i ∉ D} → ℝ) (i : Fin n) : ℝ :=
  if hi : i ∈ D then 0 else y ⟨i, hi⟩

theorem measurable_crossoverDefectRetainedVector {n : ℕ} (D : Finset (Fin n)) :
    Measurable (crossoverDefectRetainedVector D) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ D
  · simpa only [crossoverDefectRetainedVector, dite_eq_left hi] using
      (measurable_const (a := (0 : ℝ)) :
        Measurable (fun _ : {i : Fin n // i ∉ D} → ℝ ↦ (0 : ℝ)))
  · simpa only [crossoverDefectRetainedVector, dite_eq_right hi] using
      measurable_pi_apply (⟨i, hi⟩ : {i : Fin n // i ∉ D})

/-- A mark depending on the retained coordinates passes through
the exact integration of the independent Gaussian coordinates. -/
theorem lintegral_crossoverDefectPrecision_completed_marked {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) {W : ℝ} (hW : 0 < W)
    (F : ({i : Fin n // i ∉ D} → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let A := crossoverDefectPrecision q c D
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) *
      F (fun i ↦ x i.val)) =
      (ENNReal.ofReal (Real.sqrt (Real.pi / W))) ^ D.card *
        ∫⁻ y : {i : Fin n // i ∉ D} → ℝ,
          let u := crossoverDefectRetainedVector D y
          ENNReal.ofReal (Real.exp (-W * (u ⬝ᵥ A *ᵥ u))) * F y := by
  intro A
  let Bad := {i : Fin n // i ∈ D}
  let Good := {i : Fin n // i ∉ D}
  let e : Fin n ≃ Bad ⊕ Good := (Equiv.sumCompl fun i : Fin n ↦ i ∈ D).symm
  let t := fun _ : Bad ⊕ Good ↦ ℝ
  let E := (MeasurableEquiv.piCongrLeft t e).trans (MeasurableEquiv.sumPiEquivProdPi t)
  have hE : MeasurePreserving E volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi t).comp (volume_measurePreserving_piCongrLeft t e)
  have hRead (x : Fin n → ℝ) (i : Fin n) :
      Sum.elim (E x).1 (E x).2 (e i) = x i := by
    have he (j : Bad ⊕ Good) :
        Sum.elim (E x).1 (E x).2 j = (MeasurableEquiv.piCongrLeft t e x) j := by
      cases j <;> rfl
    rw [he]
    exact MeasurableEquiv.piCongrLeft_apply_apply e (β := t) x i
  have hBad (x : Fin n → ℝ) (i : Bad) : (E x).1 i = x i.val := by
    have h := hRead x i.val
    rw [show e i.val = .inl i from Equiv.sumCompl_symm_apply_pos i] at h
    exact h
  have hGood (x : Fin n → ℝ) (i : Good) : (E x).2 i = x i.val := by
    have h := hRead x i.val
    rw [show e i.val = .inr i from Equiv.sumCompl_symm_apply_neg i] at h
    exact h
  let p (s : ℝ) := ENNReal.ofReal (Real.exp (-W * s ^ 2))
  let f (b : Bad → ℝ) := ∏ i, p (b i)
  let g (y : Good → ℝ) := ENNReal.ofReal (Real.exp (-W *
    ((crossoverDefectRetainedVector D y) ⬝ᵥ A *ᵥ crossoverDefectRetainedVector D y)))
  have hp : Measurable p := by unfold p; fun_prop
  have hf : Measurable f := Finset.measurable_fun_prod _ fun i _ ↦ hp.comp (measurable_pi_apply i)
  have hg : Measurable g := by
    unfold g
    have hC : Continuous (fun u : Fin n → ℝ ↦ -W * (u ⬝ᵥ A *ᵥ u)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (Real.continuous_exp.measurable.comp
      (hC.measurable.comp (measurable_crossoverDefectRetainedVector D))).ennreal_ofReal
  have hEq (x : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) = f (E x).1 * g (E x).2 := by
    let y (i : Fin n) := if i ∈ D then 0 else x i
    have hy : crossoverDefectRetainedVector D (E x).2 = y := by
      funext i
      by_cases hi : i ∈ D
      · simp [crossoverDefectRetainedVector, y, hi]
      · simp only [crossoverDefectRetainedVector, dite_eq_right hi, y, ite_eq_right hi]
        exact hGood x ⟨i, hi⟩
    have hsum : (∑ i ∈ D, (x i) ^ 2) = ∑ i : Bad, ((E x).1 i) ^ 2 := by
      simp_rw [hBad]
      exact (Finset.sum_attach D (fun i ↦ (x i)^2)).symm
    unfold f g
    rw [hy, crossoverDefectPrecision_form_split q c D x, hsum]
    change ENNReal.ofReal (Real.exp (-W * ((y ⬝ᵥ A *ᵥ y) + ∑ i : Bad, ((E x).1 i) ^ 2))) = _
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), mul_comm]
  have hEqF (x : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) * F (fun i ↦ x i.val) =
        f (E x).1 * (g (E x).2 * F (E x).2) := by
    rw [hEq,mul_assoc,show (fun i : Good ↦ x i.val)=(E x).2 from funext fun i ↦ (hGood x i).symm]
  have hGF : Measurable (fun y ↦ g y*F y) := hg.mul hF
  have hfg : Measurable (fun z : (Bad → ℝ) × (Good → ℝ) ↦ f z.1 * (g z.2 * F z.2)) :=
    (hf.comp measurable_fst).mul (hGF.comp measurable_snd)
  refine (lintegral_congr hEqF).trans ((hE.lintegral_comp hfg).trans ?_)
  change (∫⁻ z : (Bad → ℝ) × (Good → ℝ), f z.1 * (g z.2 * F z.2)
    ∂(volume : Measure (Bad → ℝ)).prod volume) = _
  rw [lintegral_prod_mul hf.aemeasurable hGF.aemeasurable]
  have hGauss : (∫⁻ s, p s) = ENNReal.ofReal (Real.sqrt (Real.pi / W)) := by
    unfold p
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hW)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_gaussian]
  unfold f
  change (∫⁻ b : Bad → ℝ, ∏ i : Bad, p (b i)) * _ = _
  rw [lintegral_pi_prod (fun _ : Bad ↦ p) (fun _ ↦ hp), hGauss, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe]

theorem lintegral_crossoverDefectPrecision_completed {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) {W : ℝ} (hW : 0 < W) :
    let A := crossoverDefectPrecision q c D
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x)))) =
      (ENNReal.ofReal (Real.sqrt (Real.pi / W))) ^ D.card *
        ∫⁻ y : {i : Fin n // i ∉ D} → ℝ,
          let u := crossoverDefectRetainedVector D y
          ENNReal.ofReal (Real.exp (-W * (u ⬝ᵥ A *ᵥ u))) := by
  simpa only [mul_one] using
    lintegral_crossoverDefectPrecision_completed_marked q c D hW (fun _ ↦ 1) measurable_const

/-- The normalization for the remaining free coordinates is relative
to the original zero-sum Gaussian volume. -/
theorem lintegral_crossoverDefectReducedVolume_le (n : ℕ) {q c δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 0 < W) (D : Finset (Fin (n+1))) :
    let A := crossoverDefectPrecision q c D
    let b := ENNReal.ofReal (Real.sqrt (Real.pi / W)) ^ D.card
    let K := ENNReal.ofReal (Real.sqrt ((min (δ / 9) c)⁻¹ ^ (3 * D.card)))
    let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1 - q))))
    (∫⁻ y : {i : Fin (n+1) // i ∉ D} → ℝ,
      let u := crossoverDefectRetainedVector D y
      ENNReal.ofReal (Real.exp (-W * (u ⬝ᵥ A *ᵥ u)))) ≤
        b⁻¹ * K * R * ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y := by
  intro A b K R
  have hb₀ : b ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hb₁ : b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hq' : q < 1 := hbulk.trans_lt (sub_lt_self _ hδ)
  have h := lintegral_crossoverDefectQuadratic_le hq hδ hδ₁ hbulk hc hc₁ hW D
  rw [lintegral_crossoverDefectPrecision_completed q c D hW,
    lintegral_crossoverGaussian_release_sum n hq' hW] at h
  have h' := mul_le_mul' (a := b⁻¹) le_rfl h
  change b⁻¹ * (b * _) ≤ b⁻¹ * (K * (R * _)) at h'
  rw [← mul_assoc b⁻¹ b, ENNReal.inv_mul_cancel hb₀ hb₁, one_mul] at h'
  simpa only [mul_assoc] using h'

end NHBandPoisson
