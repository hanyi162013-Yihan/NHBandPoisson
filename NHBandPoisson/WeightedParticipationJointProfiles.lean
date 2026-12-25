module

public import NHBandPoisson.WeightedSiteParticipationCLT
public import NHBandPoisson.ConstantFibreObservationLaw

/-! The Gaussian participation limit is independent of any observed
geometry with a weak limit, even when its block profile is random. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def weightedProductReadout {A B X I : Type*} [Fintype I]
    (R : A → X) (w : A → I → ℝ) (Z : B → ℝ) (p : A × (I → B)) : X × ℝ :=
  (R p.1, weightedProductSum (w p.1) Z p.2)

theorem measurable_weightedProductReadout {A B X I : Type*} [Fintype I]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {R : A → X} {w : A → I → ℝ} {Z : B → ℝ}
    (hR : Measurable R) (hw : Measurable w) (hZ : Measurable Z) :
    Measurable (weightedProductReadout R w Z) := by
  apply (hR.comp measurable_fst).prodMk
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_pi_apply i).comp (hw.comp measurable_fst)).mul
    (hZ.comp ((measurable_pi_apply i).comp measurable_snd))

theorem map_weightedProductReadout_of_measurePreserving {A B C X I : Type*} [Fintype I]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X]
    (μ : Measure A) {ν : Measure B} {κ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {F : B → C} (hF : MeasurePreserving F ν κ)
    {R : A → X} {w : A → I → ℝ} {Z : C → ℝ}
    (hR : Measurable R) (hw : Measurable w) (hZ : Measurable Z) :
    (μ.prod (Measure.pi (fun _ : I ↦ ν))).map (weightedProductReadout R w (Z ∘ F)) =
      (μ.prod (Measure.pi (fun _ : I ↦ κ))).map (weightedProductReadout R w Z) := by
  let T (y : I → B) : I → C := fun i ↦ F (y i)
  have hT : MeasurePreserving T (Measure.pi (fun _ : I ↦ ν)) (Measure.pi (fun _ : I ↦ κ)) :=
    measurePreserving_pi _ _ fun _ ↦ hF
  have hMP := (MeasurePreserving.id μ).prod hT
  change (μ.prod (Measure.pi (fun _ : I ↦ ν))).map
      (weightedProductReadout R w Z ∘ Prod.map id T) = _
  rw [← Measure.map_map (measurable_weightedProductReadout hR hw hZ) hMP.measurable, hMP.map_eq]

set_option maxHeartbeats 1350000 in
theorem measureReal_weightedProductReadout_coupling_far_le {A X I : Type*} [Fintype I]
    [MeasurableSpace A] [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {R : A → X} {w : A → I → ℝ} (hR : Measurable R) (hw : Measurable w)
    (hNorm : ∀ᵐ a ∂μ, (∑ i, (w a i) ^ 2) = 1)
    (C : ProbabilityMeasure (ℝ × ℝ))
    (h₁ : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (h₂ : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (hMean : (∫ z : ℝ × ℝ, z.1 - z.2 ∂(C : Measure (ℝ × ℝ))) = 0) {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi (fun _ : I ↦ (C : Measure (ℝ × ℝ))))).real
      {p | ε < dist (weightedProductReadout R w Prod.fst p) (weightedProductReadout R w Prod.snd p)} ≤
      (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(C : Measure (ℝ × ℝ))) / ε ^ 2 := by
  let ν := Measure.pi (fun _ : I ↦ (C : Measure (ℝ × ℝ)))
  let F := weightedProductReadout R w (Prod.fst : ℝ × ℝ → ℝ)
  let G := weightedProductReadout R w (Prod.snd : ℝ × ℝ → ℝ)
  let E := {p | ε < dist (F p) (G p)}
  let d := (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(C : Measure (ℝ × ℝ))) / ε ^ 2
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_weightedProductReadout hR hw measurable_fst).dist
      (measurable_weightedProductReadout hR hw measurable_snd))
  have hd : 0 ≤ d := div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hSlice : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' E) ≤ ENNReal.ofReal d := by
    filter_upwards [hNorm] with a ha
    have hSet : Prod.mk a ⁻¹' E =
        {x | ε < dist (weightedProductSum (w a) Prod.fst x) (weightedProductSum (w a) Prod.snd x)} := by
      ext x
      simp only [E, F, G, mem_preimage, mem_ofPred_eq, weightedProductReadout, Prod.dist_eq,
        dist_self, max_eq_right dist_nonneg]
    have hBound := measureReal_weightedProductSum_coupling_far_le (w a) ha C h₁ h₂ hMean hε
    rw [hSet, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hBound
  have hFull : μ.prod ν E ≤ ENNReal.ofReal d := by
    rw [Measure.prod_apply hE]
    exact (lintegral_mono_ae hSlice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFull).trans_eq (ENNReal.toReal_ofReal hd)

theorem integral_coupling_sub_eq_zero {P Q : ProbabilityMeasure ℝ}
    (ν : ProbabilityMeasure (ℝ × ℝ)) (hPmap : ν.map Prod.fst = P) (hQmap : ν.map Prod.snd = Q)
    (hP : MemLp (id : ℝ → ℝ) 2 (P : Measure ℝ)) (hQ : MemLp (id : ℝ → ℝ) 2 (Q : Measure ℝ))
    (hm : (∫ x : ℝ, x ∂(P : Measure ℝ)) = ∫ x : ℝ, x ∂(Q : Measure ℝ)) :
    (∫ z : ℝ × ℝ, z.1 - z.2 ∂(ν : Measure (ℝ × ℝ))) = 0 := by
  let κ := (ν : Measure (ℝ × ℝ))
  have h₁ : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) κ (P : Measure ℝ) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hPmap⟩
  have h₂ : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) κ (Q : Measure ℝ) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hQmap⟩
  have hI₁ : Integrable (Prod.fst : ℝ × ℝ → ℝ) κ := (hP.comp_measurePreserving h₁).integrable (by norm_num)
  have hI₂ : Integrable (Prod.snd : ℝ × ℝ → ℝ) κ := (hQ.comp_measurePreserving h₂).integrable (by norm_num)
  have hE₁ := integral_map h₁.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  have hE₂ := integral_map h₂.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  rw [h₁.map_eq] at hE₁
  rw [h₂.map_eq] at hE₂
  rw [integral_sub hI₁ hI₂]
  exact sub_eq_zero.mpr (hE₁.symm.trans (hm.trans hE₂))

set_option maxHeartbeats 1600000 in
theorem tendsto_weightedCenteredScoreJointLaw {A B : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ρ : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (ρ n)]
    {Z : ∀ n, B n → ℝ} (hZ : ∀ n, Measurable (Z n)) (v : ℝ≥0)
    (hZLp : ∀ n, MemLp (id : ℝ → ℝ) 2 (observationLaw (ρ n) (hZ n) : Measure ℝ))
    (hZMean : ∀ n, (∫ x : ℝ, x ∂(observationLaw (ρ n) (hZ n) : Measure ℝ)) = 0)
    (hCouple : ∃ C : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, (C n).map Prod.fst = observationLaw (ρ n) (hZ n)) ∧
      (∀ n, (C n).map Prod.snd = zeroMeanGaussianLaw v) ∧
      Tendsto (fun n ↦ ∫ x : ℝ × ℝ, (x.1 - x.2) ^ 2 ∂(C n : Measure (ℝ × ℝ))) atTop (𝓝 0))
    (P : ∀ n, ProbabilityMeasure (A n)) {Q : ProbabilityMeasure X}
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q))
    {w : ∀ n, A n → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), (∑ i, (w n a i) ^ 2) = 1) :
    Tendsto (fun n ↦ observationLaw
      ((P n : Measure (A n)).prod (Measure.pi fun _ : Fin (L n) ↦ ρ (N n)))
      (measurable_weightedProductReadout (hR n) (hw n) (hZ (N n))))
      atTop (𝓝 (Q.prod (zeroMeanGaussianLaw v))) := by
  let S n := observationLaw (ρ n) (hZ n)
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := hCouple
  let ν n := (C (N n) : Measure (ℝ × ℝ))
  let μ n := (P n : Measure (A n)).prod (Measure.pi (fun _ : Fin (L n) ↦ ν n))
  let F n := weightedProductReadout (R n) (w n) (Prod.fst : ℝ × ℝ → ℝ)
  let G n := weightedProductReadout (R n) (w n) (Prod.snd : ℝ × ℝ → ℝ)
  have h₁ n : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (ν n)
      (S (N n) : Measure ℝ) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hC₁ (N n))⟩
  have h₂ n : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (ν n) ((zeroMeanGaussianLaw v) : Measure ℝ) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure (hC₂ (N n))⟩
  have hF n : Measurable (F n) := measurable_weightedProductReadout (hR n) (hw n) measurable_fst
  have hG n : Measurable (G n) := measurable_weightedProductReadout (hR n) (hw n) measurable_snd
  have hGLaw n : observationLaw (μ n) (hG n) = ((P n).map (R n)).prod (zeroMeanGaussianLaw v) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply map_prod_of_constant_fibre_law _ _ _ (hR n)
    · exact (hG n).snd
    · filter_upwards [hNorm n] with a ha
      have h := (weightedProductSumLaw_of_measurePreserving (h₂ n) (w n a) measurable_id).trans
        (weightedProductSumLaw_zeroMeanGaussian v (w n a) ha)
      exact congrArg ProbabilityMeasure.toMeasure h
  have hFLaw n : observationLaw (μ n) (hF n) =
      observationLaw ((P n : Measure (A n)).prod (Measure.pi (fun _ : Fin (L n) ↦ ρ (N n))))
        (measurable_weightedProductReadout (hR n) (hw n) (hZ (N n))) := by
    have hP : MeasurePreserving (Z (N n))
        (ρ (N n)) (S (N n) : Measure ℝ) :=
      ⟨hZ _, rfl⟩
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_weightedProductReadout_of_measurePreserving (P n : Measure (A n)) (h₁ n)
      (hR n) (hw n) measurable_id).trans
      (map_weightedProductReadout_of_measurePreserving (P n : Measure (A n)) hP
        (hR n) (hw n) measurable_id).symm
  have hWeakG : Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 (Q.prod (zeroMeanGaussianLaw v))) := by
    simp_rw [hGLaw]
    exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (hWeak.prodMk_nhds tendsto_const_nhds)
  have hGaussLp : MemLp (id : ℝ → ℝ) 2 (zeroMeanGaussianLaw v : Measure ℝ) := memLp_id_gaussianReal 2
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {p | ε < dist (G n p) (F n p)}) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n ↦ (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ν n) / ε ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ν, zero_div] using (hMoment.comp hN).div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScale
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hL₁ := (hZLp (N n)).comp_measurePreserving (h₁ n)
    have hL₂ := hGaussLp.comp_measurePreserving (h₂ n)
    have hE := integral_coupling_sub_eq_zero (C (N n)) (hC₁ (N n)) (hC₂ (N n))
      (hZLp (N n)) hGaussLp
      ((hZMean (N n)).trans (integral_id_gaussianReal (μ := 0) (v := v)).symm)
    simpa only [F, G, μ, ν, dist_comm] using
      measureReal_weightedProductReadout_coupling_far_le (P n : Measure (A n))
        (hR n) (hw n) (hNorm n) (C (N n)) hL₁ hL₂ hE hε
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hG hF hWeakG hClose
  simpa only [hFLaw] using h

set_option maxHeartbeats 1600000 in
theorem tendsto_weightedSphericalParticipationJointLaw {A : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n)) {Q : ProbabilityMeasure X}
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q))
    {w : ∀ n, A n → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), (∑ i, (w n a i) ^ 2) = 1) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (blockCoordinateShareLaw (N n + 1) (L n)))
      (measurable_weightedProductReadout (hR n) (hw n) (measurable_centeredSphericalParticipation (N n))))
      atTop (𝓝 (Q.prod participationGaussianLaw)) :=
  tendsto_weightedCenteredScoreJointLaw N L hN (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    measurable_centeredSphericalParticipation 4 memLp_id_centeredSphericalParticipationLaw_two
    integral_id_centeredSphericalParticipationLaw exists_centeredSphericalParticipation_meanSquareCoupling
    P hR hWeak hw hNorm

end NHBandPoisson
