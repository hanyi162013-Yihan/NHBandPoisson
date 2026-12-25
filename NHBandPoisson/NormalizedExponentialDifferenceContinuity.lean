module

public import NHBandPoisson.NormalizedExponentialDifferenceTail

/-! Normalized exponential differences have no atoms, and their
distribution is unchanged by negation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def normalizedExponentialPairDifference (p : (ℝ × ℝ) × (I → ℝ)) : ℝ :=
  (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i)

theorem measurable_normalizedExponentialPairDifference :
    Measurable (normalizedExponentialPairDifference (I := I)) :=
  ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).div
    (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).add
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd))

def exponentialPairWithExteriorLaw (I : Type*) [Fintype I] : Measure ((ℝ × ℝ) × (I → ℝ)) :=
  ((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : I ↦ expMeasure 1))

instance : IsProbabilityMeasure (exponentialPairWithExteriorLaw I) := by
  unfold exponentialPairWithExteriorLaw
  infer_instance

theorem ae_normalizedExponentialPairDifference_mem_Ioo :
    ∀ᵐ p ∂exponentialPairWithExteriorLaw I, normalizedExponentialPairDifference p ∈ Ioo (-1 : ℝ) 1 := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  have hX : ∀ᵐ p ∂μ, 0 < p.1 := measurePreserving_fst.quasiMeasurePreserving.ae ae_unitExp_pos
  have hY : ∀ᵐ p ∂μ, 0 < p.2 := measurePreserving_snd.quasiMeasurePreserving.ae ae_unitExp_pos
  change ∀ᵐ p ∂μ.prod ν, _
  filter_upwards [(measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (hX.and hY),
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (ae_unitExpPi_sum_nonneg (I := I))]
    with p hp hs
  have hD : 0 < p.1.1 + p.1.2 + ∑ i, p.2 i := by linarith [hp.1, hp.2]
  change -1 < (p.1.1 - p.1.2) / _ ∧ (p.1.1 - p.1.2) / _ < 1
  rw [lt_div_iff₀ hD, div_lt_iff₀ hD]
  constructor <;> linarith [hp.1, hp.2]

set_option maxHeartbeats 4700000 in
theorem ae_normalizedExponentialPairDifference_ne (t : ℝ) :
    ∀ᵐ p ∂exponentialPairWithExteriorLaw I, normalizedExponentialPairDifference p ≠ t := by
  by_cases ht : t = 1
  · filter_upwards [ae_normalizedExponentialPairDifference_mem_Ioo (I := I)] with p hp
    exact ht ▸ hp.2.ne
  let μ := expMeasure 1
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  let F := normalizedExponentialPairDifference (I := I)
  have hF : Measurable F := measurable_normalizedExponentialPairDifference
  have hSet : MeasurableSet {p | F p ≠ t} := (hF (measurableSet_singleton t)).compl
  change ∀ᵐ p ∂(μ.prod μ).prod ν, F p ≠ t
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  apply (Measure.ae_ae_comm hSet).mpr
  filter_upwards [ae_unitExpPi_sum_nonneg (I := I)] with z hz
  have hG : Measurable (fun p : ℝ × ℝ ↦ F (p, z)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hT : MeasurableSet {p : ℝ × ℝ | F (p, z) ≠ t} := (hG (measurableSet_singleton t)).compl
  apply (Measure.ae_prod_iff_ae_ae hT).mpr
  apply (Measure.ae_ae_comm hT).mpr
  filter_upwards [ae_unitExp_pos] with y hy
  let c := ((1 + t) * y + t * (∑ i, z i)) / (1 - t)
  have hVol : ∀ᵐ x : ℝ ∂volume, x ≠ c := by rw [ae_iff]; simp
  filter_upwards [ae_unitExp_nonneg, (withDensity_absolutelyContinuous _ _).ae_le hVol] with x hx hNo
  intro hEq
  have hD : 0 < x + y + ∑ i, z i := by linarith
  have h : (x - y) / (x + y + ∑ i, z i) = t := hEq
  apply hNo
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm ht))).mpr
  have hLin := (div_eq_iff hD.ne').mp h
  nlinarith

theorem map_normalizedExponentialPairDifference_neg :
    (exponentialPairWithExteriorLaw I).map (fun p ↦ -normalizedExponentialPairDifference p) =
      (exponentialPairWithExteriorLaw I).map normalizedExponentialPairDifference := by
  let μ := (expMeasure 1).prod (expMeasure 1)
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  let F := normalizedExponentialPairDifference (I := I)
  let T : (ℝ × ℝ) × (I → ℝ) → (ℝ × ℝ) × (I → ℝ) := Prod.map Prod.swap id
  have hT : MeasurePreserving T (μ.prod ν) (μ.prod ν) :=
    (Measure.measurePreserving_swap (μ := expMeasure 1) (ν := expMeasure 1)).prod (MeasurePreserving.id ν)
  have hEq : (fun p ↦ -F p) = F ∘ T := by
    funext p
    change -((p.1.1 - p.1.2) / _) = (p.1.2 - p.1.1) / (p.1.2 + p.1.1 + ∑ i, p.2 i)
    rw [← neg_div, neg_sub, add_comm p.1.2 p.1.1]
  change (μ.prod ν).map (fun p ↦ -F p) = (μ.prod ν).map F
  rw [hEq, ← Measure.map_map measurable_normalizedExponentialPairDifference hT.measurable, hT.map_eq]

private theorem real_normalizedExponentialPairDifference_nonneg_tail (t : ℝ) (ht : 0 ≤ t) :
    (exponentialPairWithExteriorLaw I).real {p | t < normalizedExponentialPairDifference p} =
      max (1 - t) 0 ^ (Fintype.card I + 1) / 2 := by
  by_cases h : t < 1
  · have hLaw := measure_unitExpPair_normalizedDifference_tail (I := I) ht h
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    change (((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : I ↦ expMeasure 1))
      {p : (ℝ × ℝ) × (I → ℝ) | t < (p.1.1 - p.1.2) / (p.1.1 + p.1.2 + ∑ i, p.2 i)}).toReal = _
    rw [hLaw, ENNReal.toReal_ofReal (by positivity)]
  rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), pow_succ, mul_zero, zero_div, measureReal_def]
  have hZero : exponentialPairWithExteriorLaw I {p | t < normalizedExponentialPairDifference p} = 0 := by
    have hAE : ∀ᵐ p ∂exponentialPairWithExteriorLaw I, ¬ t < normalizedExponentialPairDifference p := by
      filter_upwards [ae_normalizedExponentialPairDifference_mem_Ioo (I := I)] with p hp
      exact not_lt.mpr (hp.2.le.trans (not_lt.mp h))
    simpa only [not_not] using ae_iff.mp hAE
  rw [hZero, ENNReal.toReal_zero]

theorem real_normalizedExponentialPairDifference_tail (t : ℝ) :
    (exponentialPairWithExteriorLaw I).real {p | t < normalizedExponentialPairDifference p} =
      if 0 ≤ t then max (1 - t) 0 ^ (Fintype.card I + 1) / 2
      else 1 - max (1 + t) 0 ^ (Fintype.card I + 1) / 2 := by
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    exact real_normalizedExponentialPairDifference_nonneg_tail t ht
  let μ := exponentialPairWithExteriorLaw I
  let F := normalizedExponentialPairDifference (I := I)
  let E := {p | t < F p}
  have hF : Measurable F := measurable_normalizedExponentialPairDifference
  have hE : MeasurableSet E := measurableSet_lt measurable_const hF
  have hSplit : Eᶜ =ᵐ[μ] {p | -t < -F p} := by
    filter_upwards [ae_normalizedExponentialPairDifference_ne (I := I) t] with p hp
    apply propext
    change ¬ t < F p ↔ -t < -F p
    have hNe : F p ≠ t := hp
    constructor
    · exact fun h ↦ neg_lt_neg (lt_of_le_of_ne (not_lt.mp h) hNe)
    · exact fun h ↦ (neg_lt_neg_iff.mp h).not_gt
  have hSym : μ.real {p | -t < -F p} = μ.real {p | -t < F p} := by
    let NF (p : (ℝ × ℝ) × (I → ℝ)) := -F p
    have hNF : Measurable NF := hF.neg
    have hMap : μ.map NF = μ.map F := map_normalizedExponentialPairDifference_neg
    change μ.real (NF ⁻¹' Ioi (-t)) = μ.real (F ⁻¹' Ioi (-t))
    rw [← map_measureReal_apply hNF measurableSet_Ioi,
      ← map_measureReal_apply hF measurableSet_Ioi, hMap]
  have hTail := real_normalizedExponentialPairDifference_nonneg_tail (I := I) (-t) (by linarith)
  change μ.real {p | -t < F p} = _ at hTail
  have hC := measureReal_congr hSplit
  rw [measureReal_compl hE, probReal_univ, hSym, hTail, sub_neg_eq_add] at hC
  rw [ite_eq_right ht]
  change μ.real E = _
  linarith

end NHBandPoisson
