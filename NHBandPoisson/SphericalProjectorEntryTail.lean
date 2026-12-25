module

public import NHBandPoisson.FixedWidthEigenlineProjectorMarginal
public import NHBandPoisson.SphericalProjectorGaussianPair
public import NHBandPoisson.NormalizedExponentialDifferenceContinuity

/-! Each component of a width-scaled spherical off-diagonal projector
entry has an explicit finite-width tail for interior nonnegative thresholds. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate BigOperators

namespace NHBandPoisson

theorem complexPart_ofReal_mul (imag : Bool) (c : ℝ) (z : ℂ) :
    complexPart imag ((c : ℂ) * z) = c * complexPart imag z := by
  cases imag <;> simp [complexPart, Complex.mul_re, Complex.mul_im]

theorem sphericalProjectorReadout_normalizedGaussianDirection {W : ℕ} (z : Fin W → ℂ)
    (rs : Fin W × Fin W) :
    sphericalProjectorReadout (normalizedGaussianDirection z) rs =
      (((W : ℝ) * (directionLengthSq z)⁻¹ : ℝ) : ℂ) * (z rs.1 * conj (z rs.2)) := by
  let c := (Real.sqrt (directionLengthSq z))⁻¹
  have hc : c ^ 2 = (directionLengthSq z)⁻¹ := by
    rw [show c ^ 2 = ((Real.sqrt (directionLengthSq z))⁻¹) ^ 2 from rfl, inv_pow,
      Real.sq_sqrt (directionLengthSq_nonneg z)]
  change (W : ℂ) * (((c : ℂ) * z rs.1) * conj ((c : ℂ) * z rs.2)) = _
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, ← hc, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

set_option maxHeartbeats 8700000 in
theorem map_sphericalProjectorLaw_offDiagonalPart_of_embedding {W : ℕ}
    (e : Fin 2 ↪ Fin W) (imag : Bool) :
    letI := entryEmbeddingExteriorFintype e
    (sphericalProjectorLaw W).map (fun p ↦ complexPart imag (p (e 1, e 0))) =
      (exponentialPairWithExteriorLaw (EntryEmbeddingExterior e)).map
        (fun q ↦ (W : ℝ) / 2 * normalizedExponentialPairDifference q) := by
  let I := EntryEmbeddingExterior e
  let : Fintype I := entryEmbeddingExteriorFintype e
  let μ : Measure (Fin W → ℂ) := Measure.pi (fun _ : Fin W ↦ circularGaussian (1 / 2))
  let ν := exponentialPairWithExteriorLaw I
  let N (z : Fin W → ℂ) := normalizedGaussianDirection z
  let S (u : Fin W → ℂ) := sphericalProjectorReadout u
  let F (z : Fin W → ℂ) :=
    let p := projectorPartGaussianPair imag (z (e 0), z (e 1))
    ((‖p.1‖ ^ 2, ‖p.2‖ ^ 2), fun i : I ↦ ‖z i.val‖ ^ 2)
  let U (p : Fin W × Fin W → ℂ) := complexPart imag (p (e 1, e 0))
  let G (q : (ℝ × ℝ) × (I → ℝ)) := (W : ℝ) / 2 * normalizedExponentialPairDifference q
  have hF : MeasurePreserving F μ ν := measurePreserving_projectorPartGaussianPair_norms e imag
  have hN : Measurable N := measurable_normalizedGaussianDirection
  have hS : Measurable S := continuous_sphericalProjectorReadout.measurable
  have hU : Measurable U := (continuous_complexPart imag).measurable.comp (measurable_pi_apply (e 1, e 0))
  have hG : Measurable G := measurable_normalizedExponentialPairDifference.const_mul _
  have hRead (z : Fin W → ℂ) :
      complexPart imag ((S (N z)) (e 1, e 0)) =
        (W : ℝ) / 2 * (((F z).1.1 - (F z).1.2) / ((F z).1.1 + (F z).1.2 + ∑ i, (F z).2 i)) := by
    rw [show complexPart imag ((S (N z)) (e 1, e 0)) =
      complexPart imag (sphericalProjectorReadout (normalizedGaussianDirection z) (e 1, e 0)) from rfl,
      sphericalProjectorReadout_normalizedGaussianDirection, complexPart_ofReal_mul]
    let p := (z (e 0), z (e 1))
    let q := projectorPartGaussianPair imag p
    have hPart := complexPart_mul_conj_eq_projectorPartGaussianPair imag p
    change (W : ℝ) * (directionLengthSq z)⁻¹ * complexPart imag (p.2 * conj p.1) =
      (W : ℝ) / 2 * ((‖q.1‖ ^ 2 - ‖q.2‖ ^ 2) / (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + ∑ i : I, ‖z i.val‖ ^ 2))
    rw [hPart, normSq_projectorPartGaussianPair, directionLengthSq_sum_of_pair_and_exterior e z]
    simp only [p, div_eq_mul_inv]
    ring
  change (((μ.map N).map S).map U) = ν.map G
  rw [Measure.map_map hS hN, Measure.map_map hU (hS.comp hN)]
  have hEq : U ∘ (S ∘ N) = G ∘ F := funext hRead
  rw [hEq, ← Measure.map_map hG hF.measurable, hF.map_eq]

set_option maxHeartbeats 6500000 in
theorem measure_sphericalProjectorLaw_offDiagonalPart_tail_of_embedding {W : ℕ}
    (e : Fin 2 ↪ Fin W) (imag : Bool) {t : ℝ} (ht : 0 ≤ t) (ht' : t < (W : ℝ) / 2) :
    sphericalProjectorLaw W {p | t < complexPart imag (p (e 1, e 0))} =
      ENNReal.ofReal ((1 - 2 * t / (W : ℝ)) ^ (W - 1) / 2) := by
  let I := EntryEmbeddingExterior e
  let : Fintype I := entryEmbeddingExteriorFintype e
  let ν := exponentialPairWithExteriorLaw I
  let U (p : Fin W × Fin W → ℂ) := complexPart imag (p (e 1, e 0))
  let G (q : (ℝ × ℝ) × (I → ℝ)) := (W : ℝ) / 2 * normalizedExponentialPairDifference q
  have hU : Measurable U := (continuous_complexPart imag).measurable.comp (measurable_pi_apply (e 1, e 0))
  have hG : Measurable G := measurable_normalizedExponentialPairDifference.const_mul _
  let a := 2 * t / (W : ℝ)
  have hW : 0 < (W : ℝ) := by linarith
  have ha : 0 ≤ a := div_nonneg (by positivity) hW.le
  have ha' : a < 1 := (div_lt_iff₀ hW).mpr (by linarith)
  have hMap : (sphericalProjectorLaw W).map U = ν.map G :=
    map_sphericalProjectorLaw_offDiagonalPart_of_embedding e imag
  have hEq : G ⁻¹' Ioi t = {p | a < normalizedExponentialPairDifference p} := by
    ext p
    change t < (W : ℝ) / 2 * normalizedExponentialPairDifference p ↔
      a < normalizedExponentialPairDifference p
    rw [show a = t / ((W : ℝ) / 2) by unfold a; ring, div_lt_iff₀ (by positivity), mul_comm]
  change sphericalProjectorLaw W (U ⁻¹' Ioi t) = _
  rw [← Measure.map_apply hU measurableSet_Ioi, hMap, Measure.map_apply hG measurableSet_Ioi, hEq]
  change (((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : I ↦ expMeasure 1)))
      {p : (ℝ × ℝ) × (I → ℝ) | a < (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i)} = _
  rw [measure_unitExpPair_normalizedDifference_tail ha ha']
  have hc : Fintype.card I + 1 = W - 1 := by
    have h := card_entryEmbeddingExterior_finTwo e
    rw [Fintype.card_fin] at h
    change Fintype.card I + 2 = W at h
    omega
  rw [hc]

private theorem exists_embedding_for_offDiagonal {W : ℕ} (rs : Fin W × Fin W) (hrs : rs.1 ≠ rs.2) :
    ∃ e : Fin 2 ↪ Fin W, (e 1, e 0) = rs := by
  let f : Fin 2 → Fin W := ![rs.2, rs.1]
  have hf : Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, hrs.symm]
  exact ⟨⟨f, hf⟩, rfl⟩

set_option maxHeartbeats 6500000 in
theorem real_sphericalProjectorLaw_offDiagonalPart_tail {W : ℕ}
    (rs : Fin W × Fin W) (hrs : rs.1 ≠ rs.2) (imag : Bool) (t : ℝ) :
    (sphericalProjectorLaw W).real {p | t < complexPart imag (p rs)} =
      if 0 ≤ t then max (1 - 2 * t / (W : ℝ)) 0 ^ (W - 1) / 2
      else 1 - max (1 + 2 * t / (W : ℝ)) 0 ^ (W - 1) / 2 := by
  obtain ⟨e, rfl⟩ := exists_embedding_for_offDiagonal rs hrs
  let I := EntryEmbeddingExterior e
  let : Fintype I := entryEmbeddingExteriorFintype e
  let μ := sphericalProjectorLaw W
  let ν := exponentialPairWithExteriorLaw I
  let F (p : Fin W × Fin W → ℂ) := complexPart imag (p (e 1, e 0))
  let G (q : (ℝ × ℝ) × (I → ℝ)) := (W : ℝ) / 2 * normalizedExponentialPairDifference q
  let s := 2 * t / (W : ℝ)
  have hF : Measurable F := (continuous_complexPart imag).measurable.comp (measurable_pi_apply (e 1, e 0))
  have hG : Measurable G := measurable_normalizedExponentialPairDifference.const_mul _
  have hW : 0 < (W : ℝ) := by exact_mod_cast (e 0).pos
  have h0 : 0 ≤ s ↔ 0 ≤ t := by
    unfold s
    rw [le_div_iff₀ hW, zero_mul]
    constructor <;> intro h <;> linarith
  have hMap : μ.map F = ν.map G := map_sphericalProjectorLaw_offDiagonalPart_of_embedding e imag
  have hEq : G ⁻¹' Ioi t = {p | s < normalizedExponentialPairDifference p} := by
    ext p
    change t < (W : ℝ) / 2 * normalizedExponentialPairDifference p ↔
      s < normalizedExponentialPairDifference p
    rw [show s = t / ((W : ℝ) / 2) by unfold s; ring, div_lt_iff₀ (by positivity), mul_comm]
  change μ.real (F ⁻¹' Ioi t) = _
  rw [← map_measureReal_apply hF measurableSet_Ioi, hMap, map_measureReal_apply hG measurableSet_Ioi,
    hEq, real_normalizedExponentialPairDifference_tail s]
  have hc : Fintype.card I + 1 = W - 1 := by
    have h := card_entryEmbeddingExterior_finTwo e
    rw [Fintype.card_fin] at h
    change Fintype.card I + 2 = W at h
    omega
  rw [hc]
  by_cases ht : 0 ≤ t
  · simp [h0.mpr ht, ht, s]
  · simp [mt h0.mp ht, ht, s]

set_option maxHeartbeats 6300000 in
theorem ae_sphericalProjectorLaw_offDiagonalPart_ne {W : ℕ}
    (rs : Fin W × Fin W) (hrs : rs.1 ≠ rs.2) (imag : Bool) (t : ℝ) :
    ∀ᵐ p ∂sphericalProjectorLaw W, complexPart imag (p rs) ≠ t := by
  obtain ⟨e, rfl⟩ := exists_embedding_for_offDiagonal rs hrs
  let I := EntryEmbeddingExterior e
  let : Fintype I := entryEmbeddingExteriorFintype e
  let μ := sphericalProjectorLaw W
  let ν := exponentialPairWithExteriorLaw I
  let F (p : Fin W × Fin W → ℂ) := complexPart imag (p (e 1, e 0))
  let G (q : (ℝ × ℝ) × (I → ℝ)) := (W : ℝ) / 2 * normalizedExponentialPairDifference q
  have hF : Measurable F := (continuous_complexPart imag).measurable.comp (measurable_pi_apply (e 1, e 0))
  have hG : Measurable G := measurable_normalizedExponentialPairDifference.const_mul _
  have hMap : μ.map F = ν.map G := map_sphericalProjectorLaw_offDiagonalPart_of_embedding e imag
  have hW : 0 < (W : ℝ) := by exact_mod_cast (e 0).pos
  have hAtom : ∀ᵐ q ∂ν.map G, q ≠ t := by
    apply (ae_map_iff hG.aemeasurable (measurableSet_singleton t).compl).mpr
    filter_upwards [ae_normalizedExponentialPairDifference_ne (I := I) (t / ((W : ℝ) / 2))]
      with q hq
    intro h
    exact hq ((eq_div_iff (by positivity)).mpr (by simpa [G, mul_comm] using h))
  have h : ∀ᵐ q ∂μ.map F, q ≠ t := hMap.symm ▸ hAtom
  exact ae_of_ae_map hF.aemeasurable h

end NHBandPoisson
