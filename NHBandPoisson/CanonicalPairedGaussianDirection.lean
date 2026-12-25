module

public import NHBandPoisson.GaussianProjectionAlignment
public import NHBandPoisson.ScaledSpherePairGaussianReadout

/-! The two numerator squares and their common norm denominator have
an exact joint law depending only on the squared overlap parameter. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate Matrix NNReal

namespace NHBandPoisson

def canonicalPairedGaussianNumerators (n : ℕ) (r : ℝ) (z : Fin (n + 2) → ℂ) : ℝ × ℝ :=
  gaussianPairSquaredOverlapProjection r (z 0, z (Fin.succ 0))

theorem continuous_canonicalPairedGaussianNumerators (n : ℕ) :
    Continuous (fun p : ℝ × (Fin (n + 2) → ℂ) ↦ canonicalPairedGaussianNumerators n p.1 p.2) := by
  unfold canonicalPairedGaussianNumerators gaussianPairSquaredOverlapProjection gaussianPairSquaredProjection gaussianPairProjection
  fun_prop

def gaussianHeadTail (n : ℕ) (z : Fin (n + 2) → ℂ) : ℂ × (Fin (n + 1) → ℂ) :=
  (z 0, z ∘ Fin.succ)

theorem measurable_gaussianHeadTail (n : ℕ) : Measurable (gaussianHeadTail n) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ)

theorem map_circularGaussian_pi_gaussianHeadTail (n : ℕ) (σ : ℝ≥0) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map (gaussianHeadTail n) =
      (circularGaussian σ).prod (Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ circularGaussian σ) 0).map_eq
  have hFun : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℂ) 0 :
      (Fin (n + 2) → ℂ) → ℂ × (Fin (n + 1) → ℂ)) = gaussianHeadTail n := by
    funext z
    apply Prod.ext rfl
    funext j
    change z ((0 : Fin (n + 2)).succAbove j) = z j.succ
    rw [Fin.succAbove_zero]
  rw [hFun] at h
  exact h

def gaussianFirstPair (n : ℕ) (z : Fin (n + 2) → ℂ) : ℂ × ℂ := (z 0, z (Fin.succ 0))

theorem continuous_gaussianFirstPair (n : ℕ) : Continuous (gaussianFirstPair n) :=
  (continuous_apply 0).prodMk (continuous_apply (Fin.succ 0))

theorem map_circularGaussian_pi_gaussianFirstPair (n : ℕ) (σ : ℝ≥0) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map (gaussianFirstPair n) = circularGaussianPair σ := by
  let H : ℂ × (Fin (n + 1) → ℂ) → ℂ × ℂ := Prod.map id (Function.eval 0)
  have hH : Measurable H := measurable_id.prodMap (measurable_pi_apply 0)
  change (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map (H ∘ gaussianHeadTail n) = _
  rw [← Measure.map_map hH (measurable_gaussianHeadTail n), map_circularGaussian_pi_gaussianHeadTail]
  unfold H circularGaussianPair
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id,
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ circularGaussian σ) 0).map_eq]

set_option maxHeartbeats 2400000 in
theorem map_pairedGaussianNumerators_and_average_eq_canonical (n : ℕ) (σ : ℝ≥0)
    {a : Fin (n + 2) → ℂ} (ha : directionLengthSq a = 1) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map
      (fun z ↦ (sphereCoordinateProjectionSharePair a z, gaussianDirectionAverage z)) =
      (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map
        (fun z ↦ (canonicalPairedGaussianNumerators n (‖a 0‖ ^ 2) z, gaussianDirectionAverage z)) := by
  let I := Fin (n + 1)
  let J := Fin (n + 2)
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let ν := (circularGaussian σ).prod (Measure.pi (fun _ : I ↦ circularGaussian σ))
  let E := gaussianHeadTail n
  have hE : Measurable E := measurable_gaussianHeadTail n
  have hEM : μ.map E = ν := map_circularGaussian_pi_gaussianHeadTail n σ
  let c := conj (a 0)
  let r := ‖a 0‖ ^ 2
  let K (z : ℂ × (I → ℂ)) : ℝ := (‖z.1‖ ^ 2 + directionLengthSq z.2) / (n + 2 : ℕ)
  let A (z : ℂ × (I → ℂ)) := (‖z.1‖ ^ 2, ‖c * z.1 + ∑ j, conj (a j.succ) * z.2 j‖ ^ 2)
  let G (z : ℂ × (I → ℂ)) := gaussianPairSquaredOverlapProjection r (z.1, z.2 0)
  have hK : Measurable K := ((measurable_fst.norm.pow_const 2).add
    (continuous_directionLengthSq.measurable.comp measurable_snd)).div_const _
  have hA : Measurable A := (measurable_fst.norm.pow_const 2).prodMk
    (((measurable_const.mul measurable_fst).add (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))).norm.pow_const 2)
  have hG : Measurable G := (continuous_gaussianPairSquaredOverlapProjection r).measurable.comp
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hL : (fun z : J → ℂ ↦ (sphereCoordinateProjectionSharePair a z, gaussianDirectionAverage z)) =
      (fun p ↦ (A p, K p)) ∘ E := by
    funext z
    simp only [Function.comp_def, A, K, E, gaussianHeadTail, c, sphereCoordinateProjectionSharePair, gaussianDirectionAverage,
      directionLengthSq]
    rw [Fin.sum_univ_succ (fun j : J ↦ conj (a j) * z j), Fin.sum_univ_succ (fun j : J ↦ ‖z j‖ ^ 2)]
  have hR : (fun z : J → ℂ ↦ (canonicalPairedGaussianNumerators n r z, gaussianDirectionAverage z)) =
      (fun p ↦ (G p, K p)) ∘ E := by
    funext z
    simp only [Function.comp_def, G, K, E, gaussianHeadTail, canonicalPairedGaussianNumerators, gaussianDirectionAverage,
      directionLengthSq]
    rw [Fin.sum_univ_succ (fun j : J ↦ ‖z j‖ ^ 2)]
  have hA₀ : directionLengthSq (a ∘ Fin.succ) = 1 - r := by
    unfold directionLengthSq at ha ⊢
    rw [Fin.sum_univ_succ] at ha
    simp only [Function.comp_def, r]
    linarith
  obtain ⟨V, hV⟩ := exists_unitary_directionProjection_eq_scaled_eval (a ∘ Fin.succ) (0 : I)
  obtain ⟨e, he, hec⟩ := exists_unit_phase_for_norm c
  have he₁ : ‖e‖ = 1 := congrArg ((↑) : ℝ≥0 → ℝ) he
  have he₂ : (Real.sqrt r : ℂ) * e = c := by
    simpa only [c, Complex.norm_conj, r, Real.sqrt_sq (norm_nonneg (a 0))] using hec
  let T₁ (z : ℂ) := z * e
  let T₂ (z : I → ℂ) := V.val *ᵥ z
  let T := Prod.map T₁ T₂
  have hT₁ : Measurable T₁ := (continuous_id.mul continuous_const).measurable
  have hT₂ : Measurable T₂ := (continuous_const.matrix_mulVec continuous_id).measurable
  have hT : Measurable T := hT₁.prodMap hT₂
  have hTν : ν.map T = ν := by
    unfold ν T
    rw [← Measure.map_prod_map _ _ hT₁ hT₂, circularGaussian_map_mul_unit σ e he,
      show (Measure.pi (fun _ : I ↦ circularGaussian σ)).map T₂ = _ from
        map_circularGaussian_pi_mulVec σ V.val (complexUnitary_mul_conjTranspose V)]
  have hRead : (fun p : ℂ × (I → ℂ) ↦ (A p, K p)) = (fun p ↦ (G p, K p)) ∘ T := by
    funext p
    apply Prod.ext
    · apply Prod.ext
      · change ‖p.1‖ ^ 2 = ‖p.1 * e‖ ^ 2
        rw [norm_mul, he₁, mul_one]
      · change ‖c * p.1 + ∑ j, conj (a j.succ) * p.2 j‖ ^ 2 =
          ‖(Real.sqrt r : ℂ) * (p.1 * e) + (Real.sqrt (1 - r) : ℂ) * (V.val *ᵥ p.2) 0‖ ^ 2
        have hProj : (∑ j, conj (a j.succ) * p.2 j) = (Real.sqrt (1 - r) : ℂ) * (V.val *ᵥ p.2) 0 := by
          have h := hV p.2
          rw [hA₀] at h
          exact h
        rw [hProj, mul_comm p.1 e, ← mul_assoc, he₂]
    · change (‖p.1‖ ^ 2 + directionLengthSq p.2) / (n + 2 : ℕ) =
        (‖p.1 * e‖ ^ 2 + directionLengthSq (V.val *ᵥ p.2)) / (n + 2 : ℕ)
      have hLength : directionLengthSq (V.val *ᵥ p.2) = directionLengthSq p.2 :=
        sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one V.val (complexUnitary_conjTranspose_mul V) p.2
      rw [norm_mul, he₁, mul_one, hLength]
  change μ.map (fun z ↦ (sphereCoordinateProjectionSharePair a z, gaussianDirectionAverage z)) =
    μ.map (fun z ↦ (canonicalPairedGaussianNumerators n r z, gaussianDirectionAverage z))
  rw [hL, hR, ← Measure.map_map (hA.prodMk hK) hE, ← Measure.map_map (hG.prodMk hK) hE, hEM,
    hRead, ← Measure.map_map (hG.prodMk hK) hT, hTν]

end NHBandPoisson
