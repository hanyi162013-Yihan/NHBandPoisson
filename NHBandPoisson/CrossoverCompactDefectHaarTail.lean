module

public import NHBandPoisson.GinibreHaarGaussianStep
public import NHBandPoisson.GinibreClosedHaarHeightReadout
public import NHBandPoisson.CrossoverRareDefectProduct

/-! Each omitted angular step has a Haar Gaussian volume bound
with an exponential gain when its chordal energy exceeds the cutoff. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverCompactDamagedStep (k : ℕ) (t δ : ℝ) (u : ComplexUnitary (Fin k)) : ℝ≥0∞ :=
  {u | δ ≤ ginibreAngularStepEnergy u}.indicator (ginibreHaarAngularStep t) u

theorem measurable_crossoverCompactDamagedStep (k : ℕ) (t δ : ℝ) :
    Measurable (crossoverCompactDamagedStep k t δ) := by
  unfold crossoverCompactDamagedStep ginibreHaarAngularStep
  exact (measurable_ginibreAngularStepEnergy.const_mul _).exp.ennreal_ofReal.indicator
    (measurableSet_le measurable_const measurable_ginibreAngularStepEnergy)

theorem lintegral_crossoverCompactDamagedStep_le (k : ℕ) (hk : 0 < k) {t δ : ℝ}
    (ht : 0 < t) :
    (∫⁻ u, crossoverCompactDamagedStep k t δ u ∂complexUnitaryHaar (Fin k)) ≤
      ENNReal.ofReal (Real.exp (-(t/2)*δ)) *
        ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k) * Real.Gamma (((k*k:ℕ):ℝ)/2+1) *
          (t/2)^(-(((k*k:ℕ):ℝ)/2))) := by
  let C := ENNReal.ofReal (Real.exp (-(t/2)*δ))
  have hPoint (u : ComplexUnitary (Fin k)) :
      crossoverCompactDamagedStep k t δ u ≤ C * ginibreHaarAngularStep (t/2) u := by
    unfold crossoverCompactDamagedStep
    by_cases hu : δ ≤ ginibreAngularStepEnergy u
    · rw [indicator_of_mem (show u ∈ {u | δ ≤ ginibreAngularStepEnergy u} from hu)]
      unfold C ginibreHaarAngularStep
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ t/2 by positivity)
      linarith only [h]
    · rw [indicator_of_notMem (show u ∉ {u | δ ≤ ginibreAngularStepEnergy u} from hu)]
      exact bot_le
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_ginibreHaarAngularStep_le hk (by positivity : 0 < t/2))

set_option maxHeartbeats 2900000 in
theorem exists_lintegral_crossoverCompactDamagedStep_le_gaussianVolume
    (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℝ}, 0 < W → ∀ δ,
      (∫⁻ u, crossoverCompactDamagedStep k (a*W) δ u ∂complexUnitaryHaar (Fin k)) ≤
        ENNReal.ofReal (C * Real.exp (-(a/2)*W*δ)) *
          ENNReal.ofReal (Real.sqrt (Real.pi/W)) ^ (k*k) := by
  let d := k*k
  let p := (d : ℝ)/2
  let C := (20*(k:ℝ)^3)^d * Real.Gamma (p+1) * (a/2)^(-p) / (Real.sqrt Real.pi)^d
  have hCg : 0 < Real.Gamma (p+1) := Real.Gamma_pos_of_pos (by unfold p; positivity)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro W hW δ
  refine (lintegral_crossoverCompactDamagedStep_le k hk (mul_pos ha hW)).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (show 0 ≤ C*Real.exp _ by positivity)]
  congr 1
  have hP : (a*W/2)^(-p) = (a/2)^(-p) * W^(-p) := by
    rw [show a*W/2 = (a/2)*W by ring, Real.mul_rpow (by positivity) hW.le]
  have hRoot : (Real.sqrt (Real.pi/W))^d = (Real.sqrt Real.pi)^d * W^(-p) := by
    rw [Real.sqrt_div Real.pi_pos.le, div_pow, div_eq_mul_inv, show (Real.sqrt W)^d = W^p by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (W^(1/2:ℝ)) d, ← Real.rpow_mul hW.le]
      congr 1
      unfold p
      ring, ← Real.rpow_neg hW.le]
  change Real.exp (-(a*W/2)*δ) *
      ((20*(k:ℝ)^3)^d * Real.Gamma (p+1) * (a*W/2)^(-p)) = _
  rw [hP,hRoot,show -(a*W/2)*δ = -(a/2)*W*δ by ring]
  unfold C
  field_simp

theorem lintegral_prod_crossoverCompactDamagedStep_le (k : ℕ) (hk : 0 < k)
    {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℝ}, 0 < W → ∀ δ,
      (∫⁻ x : I → ComplexUnitary (Fin k), ∏ i, crossoverCompactDamagedStep k (a*W) δ (x i)
        ∂Measure.pi (fun _ : I => complexUnitaryHaar (Fin k))) ≤
        (ENNReal.ofReal (C * Real.exp (-(a/2)*W*δ)) *
          ENNReal.ofReal (Real.sqrt (Real.pi/W)) ^ (k*k)) ^ Fintype.card I := by
  obtain ⟨C, hC, H⟩ := exists_lintegral_crossoverCompactDamagedStep_le_gaussianVolume k hk ha
  refine ⟨C,hC,?_⟩
  intro W hW δ
  rw [lintegral_pi_product_of_measurable (J := I) (complexUnitaryHaar (Fin k))
    (fun _ => crossoverCompactDamagedStep k (a*W) δ) (fun _ => measurable_crossoverCompactDamagedStep k _ _),
    Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left' (H hW δ) _

theorem lintegral_crossoverCompactHaar_height_eq_closedIncrements (k l : ℕ)
    (f : (Fin (l + 1) → ComplexUnitary (Fin k)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Y : Fin (l + 1) → ComplexUnitary (Fin k), f (ginibreCyclicHeightIncrements Y)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) =
    ∫⁻ x : Fin l → ComplexUnitary (Fin k), f (ginibreClosedIncrements x)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k)) := by
  let μ := complexUnitaryHaar (Fin k)
  let P := Measure.pi (fun _ : Fin l => μ)
  have hF := hf.comp (measurable_ginibreCyclicHeightIncrements (l := l) (G := ComplexUnitary (Fin k)))
  have h := (measurePreserving_ginibreClosedHaarHeightReadout μ l).lintegral_comp hF
  change (∫⁻ Y, (f ∘ ginibreCyclicHeightIncrements) Y ∂Measure.pi (fun _ : Fin (l+1) => μ)) =
    (∫⁻ x, f (ginibreClosedIncrements x) ∂P)
  rw [← h]
  change (∫⁻ p : ComplexUnitary (Fin k) × (Fin l → ComplexUnitary (Fin k)),
    f (ginibreCyclicHeightIncrements (ginibreClosedHeightReadout p.1 (ginibreClosedIncrements p.2)))
      ∂μ.prod P) = _
  simp_rw [ginibreCyclicHeightIncrements_readout _ _ (ginibreOrderedFinProduct_closedIncrements _)]
  exact (measurePreserving_snd (μ := μ) (ν := P)).lintegral_comp (hf.comp (measurable_ginibreClosedIncrements l))

theorem lintegral_crossoverCompactClosedIncrements_rotate (k l : ℕ)
    (f : (Fin (l + 2) → ComplexUnitary (Fin k)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin (l + 1) → ComplexUnitary (Fin k), f (ginibreClosedIncrements x ∘ finRotate (l + 2))
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) =
    ∫⁻ x : Fin (l + 1) → ComplexUnitary (Fin k), f (ginibreClosedIncrements x)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k)) := by
  let : Measure.IsInvInvariant (complexUnitaryHaar (Fin k)) :=
    ⟨(measurePreserving_inv_complexUnitaryHaar (I := Fin k)).map_eq⟩
  simp_rw [← ginibreClosedIncrements_freeBridgeRotate]
  exact (measurePreserving_ginibreFreeBridgeRotate (complexUnitaryHaar (Fin k)) l).lintegral_comp
    (hf.comp (measurable_ginibreClosedIncrements (l + 1)))

end NHBandPoisson
