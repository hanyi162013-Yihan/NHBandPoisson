module

public import NHBandPoisson.WeightedParticipationJointProfiles
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Independent arrays of spherical blocks give independent Gaussian
weighted sums for every fixed finite family of profile-dependent weights. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def weightedProductFamilyReadout {A B X I J : Type*} [Fintype J]
    (R : A → X) (w : A → I → J → ℝ) (Z : B → ℝ) (p : A × (I → J → B)) : X × (I → ℝ) :=
  (R p.1, fun i ↦ weightedProductSum (w p.1 i) Z (p.2 i))

theorem measurable_weightedProductFamilyReadout {A B X I J : Type*} [Fintype J]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {R : A → X} {w : A → I → J → ℝ} {Z : B → ℝ}
    (hR : Measurable R) (hw : Measurable w) (hZ : Measurable Z) :
    Measurable (weightedProductFamilyReadout R w Z) := by
  apply (hR.comp measurable_fst).prodMk
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hw.comp measurable_fst))).mul
    (hZ.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))

theorem map_weightedProductFamilyReadout_of_measurePreserving {A B C X I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X]
    (μ : Measure A) {ν : Measure B} {κ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {F : B → C} (hF : MeasurePreserving F ν κ)
    {R : A → X} {w : A → I → J → ℝ} {Z : C → ℝ}
    (hR : Measurable R) (hw : Measurable w) (hZ : Measurable Z) :
    (μ.prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ ν)))).map
      (weightedProductFamilyReadout R w (Z ∘ F)) =
      (μ.prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ κ)))).map
        (weightedProductFamilyReadout R w Z) := by
  let M (y : J → B) : J → C := fun j ↦ F (y j)
  have hM : MeasurePreserving M (Measure.pi (fun _ : J ↦ ν)) (Measure.pi (fun _ : J ↦ κ)) :=
    measurePreserving_pi _ _ fun _ ↦ hF
  let T (y : I → J → B) : I → J → C := fun i ↦ M (y i)
  have hT : MeasurePreserving T (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ ν)))
      (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ κ))) := measurePreserving_pi _ _ fun _ ↦ hM
  have hMP := (MeasurePreserving.id μ).prod hT
  change (μ.prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ ν)))).map
      (weightedProductFamilyReadout R w Z ∘ Prod.map id T) = _
  rw [← Measure.map_map (measurable_weightedProductFamilyReadout hR hw hZ) hMP.measurable, hMP.map_eq]

set_option maxHeartbeats 1650000 in
theorem measureReal_weightedProductFamilyReadout_coupling_far_le {A X I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace A] [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {R : A → X} {w : A → I → J → ℝ} (hR : Measurable R) (hw : Measurable w)
    (hNorm : ∀ᵐ a ∂μ, ∀ i, (∑ j, (w a i j) ^ 2) = 1)
    (C : ProbabilityMeasure (ℝ × ℝ))
    (h₁ : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (h₂ : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (C : Measure (ℝ × ℝ)))
    (hMean : (∫ z : ℝ × ℝ, z.1 - z.2 ∂(C : Measure (ℝ × ℝ))) = 0) {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ (C : Measure (ℝ × ℝ)))))).real
      {p | ε < dist (weightedProductFamilyReadout R w Prod.fst p) (weightedProductFamilyReadout R w Prod.snd p)} ≤
      (Fintype.card I : ℝ) * ((∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(C : Measure (ℝ × ℝ))) / ε ^ 2) := by
  let ν := Measure.pi (fun _ : J ↦ (C : Measure (ℝ × ℝ)))
  let κ := μ.prod (Measure.pi (fun _ : I ↦ ν))
  let T (i : I) (p : A × (I → J → ℝ × ℝ)) := (p.1, p.2 i)
  let F (i : I) := weightedProductReadout R (fun a ↦ w a i) (Prod.fst : ℝ × ℝ → ℝ)
  let G (i : I) := weightedProductReadout R (fun a ↦ w a i) (Prod.snd : ℝ × ℝ → ℝ)
  let E (i : I) := {p | ε < dist (F i p) (G i p)}
  have hT (i : I) : MeasurePreserving (T i) κ (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : I ↦ ν) i)
  have hE (i : I) : MeasurableSet (E i) := by
    have hi : Measurable (fun a ↦ w a i) := (measurable_pi_apply i).comp hw
    exact measurableSet_lt measurable_const
      ((measurable_weightedProductReadout hR hi measurable_fst).dist
        (measurable_weightedProductReadout hR hi measurable_snd))
  have hIncl : {p | ε < dist (weightedProductFamilyReadout R w Prod.fst p)
      (weightedProductFamilyReadout R w Prod.snd p)} ⊆ ⋃ i, (T i) ⁻¹' E i := by
    intro p hp
    by_contra hn
    have hEach (i : I) :
        dist (weightedProductSum (w p.1 i) Prod.fst (p.2 i))
          (weightedProductSum (w p.1 i) Prod.snd (p.2 i)) ≤ ε := by
      apply le_of_not_gt
      intro hi
      apply hn (mem_iUnion.mpr ⟨i, ?_⟩)
      change ε < dist (R p.1, weightedProductSum (w p.1 i) Prod.fst (p.2 i))
        (R p.1, weightedProductSum (w p.1 i) Prod.snd (p.2 i))
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hi
    have hLe : dist (weightedProductFamilyReadout R w Prod.fst p)
        (weightedProductFamilyReadout R w Prod.snd p) ≤ ε := by
      rw [weightedProductFamilyReadout, weightedProductFamilyReadout, Prod.dist_eq,
        dist_self, max_eq_right dist_nonneg]
      exact (dist_pi_le_iff hε.le).mpr hEach
    exact (not_lt_of_ge hLe) hp
  have hTerm (i : I) : κ.real ((T i) ⁻¹' E i) ≤
      (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(C : Measure (ℝ × ℝ))) / ε ^ 2 := by
    have hEq := congrArg ENNReal.toReal ((hT i).measure_preimage (hE i).nullMeasurableSet)
    change κ.real ((T i) ⁻¹' E i) = (μ.prod ν).real (E i) at hEq
    rw [hEq]
    exact measureReal_weightedProductReadout_coupling_far_le μ hR ((measurable_pi_apply i).comp hw)
      (hNorm.mono fun _ ha ↦ ha i) C h₁ h₂ hMean hε
  calc
    _ ≤ κ.real (⋃ i, (T i) ⁻¹' E i) := measureReal_mono hIncl (measure_ne_top _ _)
    _ ≤ ∑ i, κ.real ((T i) ⁻¹' E i) := measureReal_iUnion_fintype_le _
    _ ≤ _ := (Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq (by simp [nsmul_eq_mul])

def independentZeroMeanGaussianLaw (I : Type*) [Fintype I] (v : ℝ≥0) : ProbabilityMeasure (I → ℝ) :=
  ⟨Measure.pi (fun _ : I ↦ (zeroMeanGaussianLaw v : Measure ℝ)), inferInstance⟩

set_option maxHeartbeats 1600000 in
theorem tendsto_weightedCenteredScoreFamilyJointLaw {A B : ℕ → Type*} {X I : Type*} [Fintype I]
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
    {w : ∀ n, A n → I → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod
        (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (L n) ↦ ρ (N n)))))
      (measurable_weightedProductFamilyReadout (hR n) (hw n) (hZ (N n))))
      atTop (𝓝 (Q.prod (independentZeroMeanGaussianLaw I v))) := by
  let S n := observationLaw (ρ n) (hZ n)
  obtain ⟨C, hC₁, hC₂, hMoment⟩ := hCouple
  let ν n := (C (N n) : Measure (ℝ × ℝ))
  let μ n := (P n : Measure (A n)).prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (L n) ↦ ν n)))
  let F n := weightedProductFamilyReadout (R n) (w n) (Prod.fst : ℝ × ℝ → ℝ)
  let G n := weightedProductFamilyReadout (R n) (w n) (Prod.snd : ℝ × ℝ → ℝ)
  have h₁ n : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (ν n)
      (S (N n) : Measure ℝ) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hC₁ (N n))⟩
  have h₂ n : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (ν n) ((zeroMeanGaussianLaw v) : Measure ℝ) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure (hC₂ (N n))⟩
  have hF n : Measurable (F n) := measurable_weightedProductFamilyReadout (hR n) (hw n) measurable_fst
  have hG n : Measurable (G n) := measurable_weightedProductFamilyReadout (hR n) (hw n) measurable_snd
  have hGLaw n : observationLaw (μ n) (hG n) = ((P n).map (R n)).prod (independentZeroMeanGaussianLaw I v) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply map_prod_of_constant_fibre_law _ _ _ (hR n)
    · exact (hG n).snd
    · filter_upwards [hNorm n] with a ha
      have hTerm (i : I) : MeasurePreserving (weightedProductSum (w n a i) (Prod.snd : ℝ × ℝ → ℝ))
          (Measure.pi (fun _ : Fin (L n) ↦ ν n)) ((zeroMeanGaussianLaw v) : Measure ℝ) := by
        have h := (weightedProductSumLaw_of_measurePreserving (h₂ n) (w n a i) measurable_id).trans
          (weightedProductSumLaw_zeroMeanGaussian v (w n a i) (ha i))
        exact ⟨measurable_weightedProductSum _ measurable_snd, congrArg ProbabilityMeasure.toMeasure h⟩
      exact (measurePreserving_pi _ _ hTerm).map_eq
  have hFLaw n : observationLaw (μ n) (hF n) =
      observationLaw ((P n : Measure (A n)).prod (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : Fin (L n) ↦ ρ (N n)))))
        (measurable_weightedProductFamilyReadout (hR n) (hw n) (hZ (N n))) := by
    have hP : MeasurePreserving (Z (N n))
        (ρ (N n)) (S (N n) : Measure ℝ) :=
      ⟨hZ _, rfl⟩
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_weightedProductFamilyReadout_of_measurePreserving (P n : Measure (A n)) (h₁ n)
      (hR n) (hw n) measurable_id).trans
      (map_weightedProductFamilyReadout_of_measurePreserving (P n : Measure (A n)) hP
        (hR n) (hw n) measurable_id).symm
  have hWeakG : Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 (Q.prod (independentZeroMeanGaussianLaw I v))) := by
    simp_rw [hGLaw]
    exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (hWeak.prodMk_nhds tendsto_const_nhds)
  have hGaussLp : MemLp (id : ℝ → ℝ) 2 (zeroMeanGaussianLaw v : Measure ℝ) := memLp_id_gaussianReal 2
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {p | ε < dist (G n p) (F n p)}) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n ↦ (Fintype.card I : ℝ) *
        ((∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ν n) / ε ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ν, zero_div, mul_zero] using
        ((hMoment.comp hN).div_const (ε ^ 2)).const_mul (Fintype.card I : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScale
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hL₁ := (hZLp (N n)).comp_measurePreserving (h₁ n)
    have hL₂ := hGaussLp.comp_measurePreserving (h₂ n)
    have hE := integral_coupling_sub_eq_zero (C (N n)) (hC₁ (N n)) (hC₂ (N n))
      (hZLp (N n)) hGaussLp
      ((hZMean (N n)).trans (integral_id_gaussianReal (μ := 0) (v := v)).symm)
    simpa only [F, G, μ, ν, dist_comm] using
      measureReal_weightedProductFamilyReadout_coupling_far_le (P n : Measure (A n))
        (hR n) (hw n) (hNorm n) (C (N n)) hL₁ hL₂ hE hε
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hG hF hWeakG hClose
  simpa only [hFLaw] using h

def independentParticipationGaussianLaw (I : Type*) [Fintype I] : ProbabilityMeasure (I → ℝ) :=
  independentZeroMeanGaussianLaw I 4

set_option maxHeartbeats 1600000 in
theorem tendsto_weightedSphericalParticipationFamilyJointLaw {A : ℕ → Type*} {X I : Type*} [Fintype I]
    [∀ n, MeasurableSpace (A n)] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n)) {Q : ProbabilityMeasure X}
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q))
    {w : ∀ n, A n → I → Fin (L n) → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (Measure.pi (fun _ : I ↦ blockCoordinateShareLaw (N n + 1) (L n))))
      (measurable_weightedProductFamilyReadout (hR n) (hw n) (measurable_centeredSphericalParticipation (N n))))
      atTop (𝓝 (Q.prod (independentParticipationGaussianLaw I))) :=
  tendsto_weightedCenteredScoreFamilyJointLaw N L hN (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    measurable_centeredSphericalParticipation 4 memLp_id_centeredSphericalParticipationLaw_two
    integral_id_centeredSphericalParticipationLaw exists_centeredSphericalParticipation_meanSquareCoupling
    P hR hWeak hw hNorm

end NHBandPoisson
