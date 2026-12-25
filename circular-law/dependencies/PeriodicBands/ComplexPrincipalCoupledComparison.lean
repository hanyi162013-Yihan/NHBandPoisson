module

public import PeriodicBands.ComplexPrincipalMeanDeficitEvent
public import PeriodicBands.RandomPrincipalSchurArea
public import PeriodicBands.CoupledPotentialComparison

/-! # Entropy-free finite comparison of two principal-square replacements

The two interiors may have an arbitrary joint coupling. Each individual
exterior/interior marginal is the stated product measure. The scalar
square-tail estimate is an explicit input to this finite comparison; the
original-law uniform estimate supplies that input in the next application.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

theorem complex_principal_coupled_potential_comparison {Ω Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m) (hWM : w ≤ m)
    (lawsX lawsY : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (hBF : Integrable (fun q => matrixFrobeniusSq (B q)) ρ)
    (hCF : Integrable (fun q => matrixFrobeniusSq (C q)) ρ)
    (hEF : Integrable (fun q => matrixFrobeniusSq (E q)) ρ)
    (o : Λ → Ω) (x y : Λ → Fin w → Fin w → ℂ)
    (hReadX : MeasurePreserving (fun q => (o q, x q)) μ
      (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (lawsX i j).law)))))
    (hReadY : MeasurePreserving (fun q => (o q, y q)) μ
      (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (lawsY i j).law)))))
    (k ε p : ℝ) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (hPointX : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (lawsX i j).law))).real
        {t | ¬IsUnit (complexRectangularNoise θ t + Q) ∨
          k + ε * graphLogVolume Q < complexDenseSquareLogMean θ Q - Real.log ‖(complexRectangularNoise θ t + Q).det‖} ≤ p)
    (hPointY : ∀ Q : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (lawsY i j).law))).real
        {t | ¬IsUnit (complexRectangularNoise θ t + Q) ∨
          k + ε * graphLogVolume Q < complexDenseSquareLogMean θ Q - Real.log ‖(complexRectangularNoise θ t + Q).det‖} ≤ p)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (V : ℝ)
    (hFX : Integrable (fun q => matrixFrobeniusSq
      (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q)))) μ)
    (hFY : Integrable (fun q => matrixFrobeniusSq
      (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q)))) μ)
    (hMeanX : (∫ q, matrixFrobeniusSq
      (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ))
    (hMeanY : (∫ q, matrixFrobeniusSq
      (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ)) :
    let G := volume.real s * (∫ q, matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 +
      matrixFrobeniusSq (E q) + (w : ℝ) * Real.log 2 ∂ρ) +
      ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) + (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s)
    (∫ q : Λ × ℂ,
      |normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2 -
       normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (y q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2|
      ∂μ.prod (volume.restrict s)) ≤
      (volume.real s * k + ε * G) / (w + m : ℕ) + volume.real s / (w + m : ℕ) +
        Real.sqrt (volume.real s * (2 * p) * (4 * potentialAreaSquareBudget s V)) := by
  letI : Nonempty (Fin w) := Fin.pos_iff_nonempty.mp hw
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := μ.prod (volume.restrict s)
  let X := fun q => Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q))
  let Y := fun q => Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q))
  let H := fun q : Λ × ℂ => complexPrincipalLogMeanCenter θ (B (o q.1)) (C (o q.1)) (E (o q.1)) q.2
  let F := fun q : Λ × ℂ => graphLogVolume (principalSchurDeformation (B (o q.1)) (C (o q.1)) (E (o q.1)) q.2)
  let a := fun q : Λ × ℂ => (k + ε * F q) / (w + m : ℕ)
  let G := volume.real s * (∫ q, matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 +
    matrixFrobeniusSq (E q) + (w : ℝ) * Real.log 2 ∂ρ) +
    ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) + (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s)
  have hO : MeasurePreserving o μ ρ := measurePreserving_fst.comp hReadX
  have hx : Measurable x := hReadX.measurable.snd
  have hy : Measurable y := hReadY.measurable.snd
  have hBo := hB.comp hO.measurable
  have hCo := hC.comp hO.measurable
  have hEo := hE.comp hO.measurable
  have hX : Measurable X := complex_principal_block_measurable θ x _ _ _ hx hBo hCo hEo
  have hY : Measurable Y := complex_principal_block_measurable θ y _ _ _ hy hBo hCo hEo
  have hGraph := random_principal_schur_graph_area ρ hw hm hWM B C E hB hC hE hBF hCF hEF s hs hz2
  have hLift := hO.prod (MeasurePreserving.id ((volume : Measure ℂ).restrict s))
  have hF : Integrable F ν := hLift.integrable_comp_of_integrable hGraph.1
  have hFG : (∫ q, F q ∂ν) ≤ G := by
    have hEq := integral_comp_measurePreserving hLift hGraph.1.aestronglyMeasurable
    exact hEq.trans_le hGraph.2
  have ha : Integrable a ν := ((integrable_const k).add (hF.const_mul ε)).div_const _
  have ha0 (q : Λ × ℂ) : 0 ≤ a q :=
    div_nonneg (add_nonneg hk (mul_nonneg hε (graphLogVolume_nonneg _))) (Nat.cast_nonneg _)
  have hArea : ν.real Set.univ = volume.real s := by
    change (μ.prod (volume.restrict s)).real Set.univ = _
    rw [← Set.univ_prod_univ, measureReal_prod_prod, probReal_univ, one_mul]
    simp only [measureReal_def, Measure.restrict_apply_univ]
  have hCost : (∫ q, a q ∂ν) ≤ (volume.real s * k + ε * G) / (w + m : ℕ) := by
    change (∫ q, (k + ε * F q) / (w + m : ℕ) ∂ν) ≤ _
    rw [integral_div, integral_add (integrable_const k) (hF.const_mul ε), integral_const_mul, integral_const,
      hArea, smul_eq_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hFG hε]
  have hRx := complex_principal_upper_loss_readout_area ρ μ hw hm lawsX θ hell hU hθ B C E hB hC hE
    (fun q => (o q, x q)) hReadX s hs
  have hRy := complex_principal_upper_loss_readout_area ρ μ hw hm lawsY θ hell hU hθ B C E hB hC hE
    (fun q => (o q, y q)) hReadY s hs
  let EX := complexPrincipalSquareMeanDeficitEvent θ x (B ∘ o) (C ∘ o) (E ∘ o) k ε
  let EY := complexPrincipalSquareMeanDeficitEvent θ y (B ∘ o) (C ∘ o) (E ∘ o) k ε
  have hEX : MeasurableSet EX := complex_principal_square_deficit_event_measurable hw hm θ x _ _ _ hx hBo hCo hEo k ε
  have hEY : MeasurableSet EY := complex_principal_square_deficit_event_measurable hw hm θ y _ _ _ hy hBo hCo hEo k ε
  have hFiber : ∀ᵐ z ∂volume.restrict s, μ.real ((fun q => (q, z)) ⁻¹' (EX ∪ EY)) ≤ 2 * p := by
    apply ae_of_all
    intro z
    have hPx := complex_principal_square_deficit_event_readout_bound ρ μ hw hm lawsX θ B C E hB hC hE
      (fun q => (o q, x q)) hReadX k ε p hPointX z
    have hPy := complex_principal_square_deficit_event_readout_bound ρ μ hw hm lawsY θ B C E hB hC hE
      (fun q => (o q, y q)) hReadY k ε p hPointY z
    change μ.real ((fun q => (q, z)) ⁻¹' EX) ≤ p at hPx
    change μ.real ((fun q => (q, z)) ⁻¹' EY) ≤ p at hPy
    rw [Set.preimage_union]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hUnit := random_shifted_matrix_isUnit_ae μ (E ∘ o) hEo s
  have hGood : ∀ᵐ q ∂ν, q ∉ EX ∪ EY → H q - a q ≤ normalizedLogDet (X q.1) q.2 ∧
      H q - a q ≤ normalizedLogDet (Y q.1) q.2 := by
    filter_upwards [hUnit] with q hq
    intro hqGood
    have hNot : q ∉ EX ∧ q ∉ EY := by simpa only [Set.mem_union, not_or] using hqGood
    exact ⟨complex_principal_square_deficit_event_success θ x (B ∘ o) (C ∘ o) (E ∘ o) k ε q hq hNot.1,
      complex_principal_square_deficit_event_success θ y (B ∘ o) (C ∘ o) (E ∘ o) k ε q hq hNot.2⟩
  have hMX : (∫ q, matrixFrobeniusSq (X q) ∂μ) ≤ V * Fintype.card (Fin w ⊕ Fin m) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hMeanX
  have hMY : (∫ q, matrixFrobeniusSq (Y q) ∂μ) ≤ V * Fintype.card (Fin w ⊕ Fin m) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hMeanY
  have hRaw := coupled_potential_common_center_comparison μ X Y hX hY hFX hFY hMX hMY s hs hz2
    H a ha ha0 hRx.1 hRy.1 (hEX.union hEY) (mul_nonneg (by norm_num) hp) hFiber hGood
  have hN : (0 : ℝ) < (w + m : ℕ) := by exact_mod_cast (by omega : 0 < w + m)
  have hReverse : (∫ q : Λ × ℂ, max 0 (normalizedLogDet (X q.1) q.2 - H q) ∂ν) +
      (∫ q : Λ × ℂ, max 0 (normalizedLogDet (Y q.1) q.2 - H q) ∂ν) ≤ volume.real s / (w + m : ℕ) := by
    have hDiv : volume.real s / (2 * (w + m : ℕ)) + volume.real s / (2 * (w + m : ℕ)) =
        volume.real s / (w + m : ℕ) := by field_simp; ring
    exact (add_le_add hRx.2 hRy.2).trans_eq hDiv
  change (∫ q : Λ × ℂ, |normalizedLogDet (X q.1) q.2 - normalizedLogDet (Y q.1) q.2| ∂ν) ≤ _
  dsimp only [ν] at hCost hReverse
  linarith

end PeriodicBands
