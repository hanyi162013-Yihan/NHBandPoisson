module

public import NHBandPoisson.FiniteWindowMeanIntensity
public import NHBandPoisson.PartitionWindowMomentBounds

/-! The position-sensitive Poisson approximation in terms of the
ordinary expected counts and the multiple-hit contribution. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem integrable_multipleHitCount_finitePointWindowCount (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B : Set ℂ} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ multipleHitCount (finitePointWindowCount (X ω) B:ℝ)) μ := by
  let F (ω : Ω) := (finitePointWindowCount (X ω) B:ℝ)
  have hF : Measurable F := (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_finitePointWindowCount hX hB)
  have hG := measurable_multipleHitCount.comp hF
  apply (integrable_finitePointWindowCount_real μ hX hB).mono' hG.aestronglyMeasurable
  apply ae_of_all
  intro ω
  change ‖multipleHitCount (F ω)‖≤F ω
  unfold multipleHitCount
  have h₀ : 0≤F ω := Nat.cast_nonneg _
  split_ifs
  · exact (Real.norm_of_nonneg h₀).le
  · simpa only [norm_zero] using h₀

set_option maxHeartbeats 1300000 in
theorem oneHitWindowIntensity_mass_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→J→ℂ} (hX : Measurable X) {B : Set ℂ} (hB : MeasurableSet B) :
    let Y := windowState B ∘ X
    let σ := oneHitIntensity μ Y
    let τ := meanWindowIntensity μ X B
    let e := ∫ ω,(finitePointWindowCount (X ω) B:ℝ) ∂μ
    let d := ∫ ω,multipleHitCount (finitePointWindowCount (X ω) B:ℝ) ∂μ
    (σ univ).toReal^2≤e^2 ∧ μ.real {ω | 2≤(Y ω).1}≤d ∧ (τ univ).toReal-(σ univ).toReal=d := by
  intro Y σ τ e d
  let n (ω : Ω) := finitePointWindowCount (X ω) B
  let H : Set Ω := {ω | (Y ω).1=1}
  let K : Set Ω := {ω | 2≤(Y ω).1}
  have hY : Measurable Y := (measurable_windowState hB).comp hX
  have hnM : Measurable (fun ω ↦ (Y ω).1) := measurable_fst.comp hY
  have hH : MeasurableSet H := (measurableSet_singleton (1:ℕ)).preimage hnM
  have hK : MeasurableSet K := (Set.to_countable {n : ℕ | 2≤n}).measurableSet.preimage hnM
  have hn (ω : Ω) : (Y ω).1=n ω := windowState_count B (X ω)
  have hMass : (τ univ).toReal=e := meanWindowIntensity_real_univ μ hX hB
  have hσ : σ≤τ := oneHitIntensity_windowState_le_mean μ hX hB
  have hFirstBound : (σ univ).toReal≤e := (ENNReal.toReal_mono (measure_ne_top τ _) (hσ univ)).trans_eq hMass
  refine ⟨pow_le_pow_left₀ ENNReal.toReal_nonneg hFirstBound 2,?_,?_⟩
  · change μ.real K≤d
    rw [← integral_indicator_one hK]
    have hIndicator : Integrable (K.indicator (1:Ω→ℝ)) μ := (integrable_const _).indicator hK
    apply integral_mono hIndicator (integrable_multipleHitCount_finitePointWindowCount μ hX hB)
    intro ω
    by_cases hω : ω∈K
    · have he : 2≤n ω := (hn ω) ▸ (show 2≤(Y ω).1 from hω)
      have h₂ : (2:ℝ)≤n ω := by exact_mod_cast he
      rw [Set.indicator_of_mem hω,Pi.one_apply]
      change (1:ℝ)≤multipleHitCount (n ω:ℝ)
      rw [multipleHitCount,ite_eq_left h₂]
      linarith
    · rw [Set.indicator_of_notMem hω]
      unfold multipleHitCount
      exact ite_nonneg (Nat.cast_nonneg _) le_rfl
  · have hOne : (σ univ).toReal=∫ ω,H.indicator (1:Ω→ℝ) ω ∂μ := by
      rw [show σ univ=μ H from oneHitIntensity_univ μ hY,integral_indicator_one hH]
      rfl
    have hIC := integrable_finitePointWindowCount_real μ hX hB
    have hIH : Integrable (H.indicator (1:Ω→ℝ)) μ := (integrable_const _).indicator hH
    rw [hMass,hOne]
    change (∫ ω,(n ω:ℝ) ∂μ)-(∫ ω,H.indicator (1:Ω→ℝ) ω ∂μ)=_
    rw [← integral_sub hIC hIH]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    change (n ω:ℝ)-H.indicator (1:Ω→ℝ) ω=multipleHitCount (n ω:ℝ)
    by_cases h₂ : 2≤n ω
    · have hNot : ω∉H := by
        intro hω
        have he : n ω=1 := (hn ω) ▸ (show (Y ω).1=1 from hω)
        omega
      have h₂R : (2:ℝ)≤n ω := by exact_mod_cast h₂
      rw [Set.indicator_of_notMem hNot,sub_zero,multipleHitCount,ite_eq_left h₂R]
    · have he : n ω=0 ∨ n ω=1 := by omega
      rcases he with h₀|h₁
      · have hNot : ω∉H := by
          intro hω
          have hn1 : n ω=1 := (hn ω) ▸ (show (Y ω).1=1 from hω)
          omega
        rw [Set.indicator_of_notMem hNot,h₀]
        norm_num [multipleHitCount]
      · have hMem : ω∈H := by
          change (Y ω).1=1
          exact (hn ω).trans h₁
        rw [Set.indicator_of_mem hMem,Pi.one_apply,h₁]
        norm_num [multipleHitCount]

variable {I : Type*} [Fintype I] {Ωs Js : I→Type*}
  [∀ i,MeasurableSpace (Ωs i)] [∀ i,Fintype (Js i)]

def independentWindowConfigurationLaw (μ : ∀ i,Measure (Ωs i)) (X : ∀ i,Ωs i→Js i→ℂ)
    (B : Set ℂ) : Measure PlanarVagueMeasure :=
  independentConfigurationLaw μ (fun i ↦ windowState B ∘ X i)

set_option maxHeartbeats 1250000 in
theorem abs_independentWindowConfigurationLaw_sub_Poisson_le_of_moments
    (μ : ∀ i,Measure (Ωs i)) [∀ i,IsProbabilityMeasure (μ i)] (X : ∀ i,Ωs i→Js i→ℂ)
    (hX : ∀ i,Measurable (X i)) {B : Set ℂ} (hB : MeasurableSet B)
    {S : Set PlanarVagueMeasure} (hS : MeasurableSet S) :
    let τ (i : I) := meanWindowIntensity (μ i) (X i) B
    |(independentWindowConfigurationLaw μ X B).real S-(law (∑ i,τ i):Measure PlanarVagueMeasure).real S|≤
      (∑ i,(∫ ω,(finitePointWindowCount (X i ω) B:ℝ) ∂μ i)^2)+
      2*(∑ i,∫ ω,multipleHitCount (finitePointWindowCount (X i ω) B:ℝ) ∂μ i) := by
  intro τ
  let Y (i : I) := windowState B ∘ X i
  let σ (i : I) := oneHitIntensity (μ i) (Y i)
  let e (i : I) := ∫ ω,(finitePointWindowCount (X i ω) B:ℝ) ∂μ i
  let d (i : I) := ∫ ω,multipleHitCount (finitePointWindowCount (X i ω) B:ℝ) ∂μ i
  let q (i : I) := (μ i).real {ω | 2≤(Y i ω).1}
  have hY (i : I) : Measurable (Y i) := (measurable_windowState hB).comp (hX i)
  have hV := abs_independentConfigurationLaw_sub_Poisson_le_of_intensity μ Y hY
    (fun i ω ↦ padState_windowState B (X i ω)) τ
    (fun i ↦ oneHitIntensity_windowState_le_mean (μ i) (hX i) hB) hS
  have hMom (i : I) : ((σ i) univ).toReal^2≤e i^2 ∧ q i≤d i ∧
      ((τ i) univ).toReal-((σ i) univ).toReal=d i :=
    oneHitWindowIntensity_mass_moments (μ i) (hX i) hB
  change |(independentWindowConfigurationLaw μ X B).real S-(law (∑ i,τ i):Measure PlanarVagueMeasure).real S|≤
    (∑ i,(q i+((σ i) univ).toReal^2))+(∑ i,(((τ i) univ).toReal-((σ i) univ).toReal)) at hV
  apply hV.trans
  have hSum : (∑ i,(q i+((σ i) univ).toReal^2))≤(∑ i,(d i+e i^2)) :=
    Finset.sum_le_sum fun i _ ↦ add_le_add (hMom i).2.1 (hMom i).1
  have hEq : (∑ i,(((τ i) univ).toReal-((σ i) univ).toReal))=∑ i,d i :=
    Finset.sum_congr rfl fun i _ ↦ (hMom i).2.2
  change (∑ i,(q i+((σ i) univ).toReal^2))+(∑ i,(((τ i) univ).toReal-((σ i) univ).toReal))≤_
  rw [hEq]
  calc
    _≤(∑ i,(d i+e i^2))+(∑ i,d i) := add_le_add hSum le_rfl
    _=_ := by rw [Finset.sum_add_distrib]; ring

end

end NHBandPoisson.FinitePlanarPoisson
