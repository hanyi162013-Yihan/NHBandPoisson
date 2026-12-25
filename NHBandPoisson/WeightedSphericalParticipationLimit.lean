module

public import NHBandPoisson.RealWeakSecondMomentCoupling
public import NHBandPoisson.WeightedGaussianSums

/-! A mean-square Gaussian coupling controls weighted participation
sums uniformly over the number of blocks and all unit square-sum weights. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem weightedProductSumLaw_of_measurePreserving {I X Y : Type*} [Fintype I]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : X → Y} (hF : MeasurePreserving F μ ν)
    (w : I → ℝ) {Z : Y → ℝ} (hZ : Measurable Z) :
    weightedProductSumLaw μ w (hZ.comp hF.measurable) = weightedProductSumLaw ν w hZ := by
  let T (x : I → X) : I → Y := fun i ↦ F (x i)
  have hT : MeasurePreserving T (Measure.pi (fun _ : I ↦ μ)) (Measure.pi (fun _ : I ↦ ν)) :=
    measurePreserving_pi _ _ fun _ ↦ hF
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun _ : I ↦ μ)).map (weightedProductSum w Z ∘ T) =
    (Measure.pi (fun _ : I ↦ ν)).map (weightedProductSum w Z)
  rw [← Measure.map_map (measurable_weightedProductSum w hZ) hT.measurable, hT.map_eq]

set_option maxHeartbeats 1250000 in
theorem measureReal_weightedProductSum_coupling_far_le {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : (∑ i, (w i) ^ 2) = 1) (C : ProbabilityMeasure (ℝ × ℝ))
    (h₁ : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (h₂ : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (hMean : (∫ z : ℝ × ℝ, z.1 - z.2 ∂(C : Measure (ℝ × ℝ))) = 0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : I ↦ (C : Measure (ℝ × ℝ)))).real
      {x | ε < dist (weightedProductSum w Prod.fst x) (weightedProductSum w Prod.snd x)} ≤
      (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(C : Measure (ℝ × ℝ))) / ε ^ 2 := by
  let D (z : ℝ × ℝ) := z.1 - z.2
  let ν := (C : Measure (ℝ × ℝ))
  let μ := Measure.pi (fun _ : I ↦ ν)
  let S := weightedProductSum w D
  have hD : MemLp D 2 ν := h₁.sub h₂
  have hS : MemLp S 2 μ := memLp_weightedProductSum_two ν w hD
  have hSMean : (∫ x, S x ∂μ) = 0 := by
    rw [integral_weightedProductSum ν w hD, hMean, mul_zero]
  have hVar : variance S μ = ∫ z, (z.1 - z.2) ^ 2 ∂ν := by
    rw [variance_weightedProductSum ν w hD, hw, one_mul, variance_eq_sub hD]
    change (∫ z, (z.1 - z.2) ^ 2 ∂ν) - (∫ z, z.1 - z.2 ∂ν) ^ 2 = _
    rw [hMean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have hDist (x : I → ℝ × ℝ) :
      dist (weightedProductSum w Prod.fst x) (weightedProductSum w Prod.snd x) = |S x| := by
    simp only [Real.dist_eq, S, weightedProductSum, D, mul_sub, Finset.sum_sub_distrib]
  have h := meas_ge_le_variance_div_sq hS hε
  rw [hSMean, hVar] at h
  have hT := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (sq_nonneg _))] at hT
  change μ.real {x | ε < dist (weightedProductSum w Prod.fst x) (weightedProductSum w Prod.snd x)} ≤ _
  refine (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top μ _)).trans hT
  change ε ≤ |S x - 0|
  rw [sub_zero]
  exact (show ε < dist (weightedProductSum w Prod.fst x) (weightedProductSum w Prod.snd x) from hx).le.trans_eq
    (hDist x)

theorem exists_centeredSphericalParticipation_meanSquareCoupling :
    ∃ C : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, (C n).map Prod.fst = centeredSphericalParticipationLaw n) ∧
      (∀ n, (C n).map Prod.snd = participationGaussianLaw) ∧
      Tendsto (fun n ↦ ∫ x : ℝ × ℝ, (x.1 - x.2) ^ 2 ∂(C n : Measure (ℝ × ℝ))) atTop (𝓝 0) :=
  exists_realLaw_meanSquareCoupling_of_weak _ _ tendsto_centeredSphericalParticipationLaw
    memLp_id_centeredSphericalParticipationLaw_two memLp_id_participationGaussianLaw_two
    tendsto_integral_sq_centeredSphericalParticipationLaw

set_option maxHeartbeats 1450000 in
theorem tendsto_weightedSphericalParticipationLaw (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (w : (n : ℕ) → Fin (L n) → ℝ) (hw : ∀ n, (∑ i, (w n i) ^ 2) = 1) :
    Tendsto (fun n ↦ weightedProductSumLaw (sphericalCoordinateShareLaw (N n + 1)) (w n)
      (measurable_centeredSphericalParticipation (N n))) atTop (𝓝 participationGaussianLaw) := by
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := exists_centeredSphericalParticipation_meanSquareCoupling
  let ν n := (C (N n) : Measure (ℝ × ℝ))
  let μ n := Measure.pi (fun _ : Fin (L n) ↦ ν n)
  let F n := weightedProductSum (w n) (Prod.fst : ℝ × ℝ → ℝ)
  let G n := weightedProductSum (w n) (Prod.snd : ℝ × ℝ → ℝ)
  have h₁ n : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (ν n)
      (centeredSphericalParticipationLaw (N n) : Measure ℝ) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hC₁ (N n))⟩
  have h₂ n : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (ν n) (participationGaussianLaw : Measure ℝ) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure (hC₂ (N n))⟩
  have hF n : Measurable (F n) := measurable_weightedProductSum _ measurable_fst
  have hG n : Measurable (G n) := measurable_weightedProductSum _ measurable_snd
  have hGLaw n : observationLaw (μ n) (hG n) = participationGaussianLaw := by
    change weightedProductSumLaw (ν n) (w n) measurable_snd = _
    exact (weightedProductSumLaw_of_measurePreserving (h₂ n) (w n) measurable_id).trans
      (weightedProductSumLaw_participationGaussian _ (hw n))
  have hFLaw n : observationLaw (μ n) (hF n) =
      weightedProductSumLaw (sphericalCoordinateShareLaw (N n + 1)) (w n)
        (measurable_centeredSphericalParticipation (N n)) := by
    have hP : MeasurePreserving (centeredSphericalParticipation (N n))
        (sphericalCoordinateShareLaw (N n + 1)) (centeredSphericalParticipationLaw (N n) : Measure ℝ) :=
      ⟨measurable_centeredSphericalParticipation _, rfl⟩
    change weightedProductSumLaw (ν n) (w n) measurable_fst = _
    exact (weightedProductSumLaw_of_measurePreserving (h₁ n) (w n) measurable_id).trans
      (weightedProductSumLaw_of_measurePreserving hP (w n) measurable_id).symm
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (G n x) (F n x)}) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n ↦ (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ν n) / ε ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ν, zero_div] using (hMoment.comp hN).div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScale
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hL₁ := (memLp_id_centeredSphericalParticipationLaw_two (N n)).comp_measurePreserving (h₁ n)
    have hL₂ := memLp_id_participationGaussianLaw_two.comp_measurePreserving (h₂ n)
    have hE₁ := integral_map (h₁ n).aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
    have hE₂ := integral_map (h₂ n).aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
    rw [(h₁ n).map_eq] at hE₁
    rw [(h₂ n).map_eq] at hE₂
    change (∫ y : ℝ, y ∂(centeredSphericalParticipationLaw (N n) : Measure ℝ)) =
      ∫ z : ℝ × ℝ, z.1 ∂ν n at hE₁
    change (∫ y : ℝ, y ∂(participationGaussianLaw : Measure ℝ)) =
      ∫ z : ℝ × ℝ, z.2 ∂ν n at hE₂
    rw [integral_id_centeredSphericalParticipationLaw] at hE₁
    rw [integral_id_participationGaussianLaw] at hE₂
    have hE : (∫ z : ℝ × ℝ, z.1 - z.2 ∂ν n) = 0 := by
      have e₁ : Integrable (Prod.fst : ℝ × ℝ → ℝ) (ν n) := hL₁.integrable (by norm_num)
      have e₂ : Integrable (Prod.snd : ℝ × ℝ → ℝ) (ν n) := hL₂.integrable (by norm_num)
      rw [integral_sub e₁ e₂]
      exact sub_eq_zero.mpr (hE₁.symm.trans hE₂)
    simpa only [F, G, μ, ν, dist_comm] using
      measureReal_weightedProductSum_coupling_far_le (w n) (hw n) (C (N n)) hL₁ hL₂ hE hε
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hG hF
    (by simpa only [hGLaw] using (tendsto_const_nhds (x := participationGaussianLaw))) hClose
  simpa only [hFLaw] using h

end NHBandPoisson
