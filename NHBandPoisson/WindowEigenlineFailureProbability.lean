module

public import NHBandPoisson.OpenLocalizationCounts
public import NHBandPoisson.BorelWindowCountCoupling
public import NHBandPoisson.PointwiseSpectralAdjoint

/-! An expected eigenline failure count controls the probability of
any left or right failure in an unfolded observation window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def indexedEigenpairCountingMeasure
    (μ : Measure (BandMatrix W L))
    (F : Fin (Fintype.card (Site W L)) → BandMatrix W L → EigenpairMark W L) :
    Measure (EigenpairMark W L) :=
  ∑ j,μ.map (F j)

theorem lintegral_indexedEigenpairCount_eq
    (μ : Measure (BandMatrix W L))
    (F : Fin (Fintype.card (Site W L)) → BandMatrix W L → EigenpairMark W L)
    (hF : ∀ j,Measurable (F j)) {D : Set (EigenpairMark W L)} (hD : MeasurableSet D) :
    (∫⁻ A,∑ j,D.indicator (1:EigenpairMark W L→ℝ≥0∞) (F j A) ∂μ)=
      indexedEigenpairCountingMeasure μ F D := by
  let g (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :=
    D.indicator (1:EigenpairMark W L→ℝ≥0∞) (F j A)
  have hg j : Measurable (g j) := (measurable_const.indicator hD).comp (hF j)
  change (∫⁻ A,∑ j,g j A ∂μ)=(∑ j,μ.map (F j)) D
  rw [lintegral_finsetSum _ (fun j _ ↦ hg j),Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (∫⁻ A,D.indicator (1:EigenpairMark W L→ℝ≥0∞) (F j A) ∂μ)=_
  calc
    _ = ∫⁻ p,D.indicator (1:EigenpairMark W L→ℝ≥0∞) p ∂μ.map (F j) :=
      (lintegral_map ((measurable_const.indicator hD) :
        Measurable (D.indicator (1:EigenpairMark W L→ℝ≥0∞))) (hF j)).symm
    _ = _ := lintegral_indicator_one hD

theorem measure_exists_indexedEigenpair_le_count
    (μ : Measure (BandMatrix W L))
    (F : Fin (Fintype.card (Site W L)) → BandMatrix W L → EigenpairMark W L)
    (hF : ∀ j,Measurable (F j)) {D : Set (EigenpairMark W L)} (hD : MeasurableSet D) :
    μ {A | ∃ j,F j A∈D} ≤ indexedEigenpairCountingMeasure μ F D := by
  have h : {A | ∃ j,F j A∈D}=⋃ j,F j ⁻¹' D := by ext A; simp
  rw [h,indexedEigenpairCountingMeasure,Measure.finsetSum_apply]
  refine (measure_iUnion_fintype_le μ (fun j ↦ F j ⁻¹' D)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ ↦ (Measure.map_apply (hF j) hD).symm

def eigenlineWindowFailures {W L : ℕ} (U : Set ℂ) (S : Set (BandMatrix W L)) : Set (BandMatrix W L) :=
  {A | ∃ j,indexedRightEigenpair j A∈U×ˢSᶜ} ∪ {A | ∃ j,indexedLeftEigenpair j A∈U×ˢSᶜ}

theorem measurableSet_eigenlineWindowFailures {U : Set ℂ} {S : Set (BandMatrix W L)}
    (hU : MeasurableSet U) (hS : MeasurableSet S) : MeasurableSet (eigenlineWindowFailures U S) := by
  let D := U×ˢSᶜ
  have he (F : Fin (Fintype.card (Site W L)) → BandMatrix W L → EigenpairMark W L) :
      {A | ∃ j,F j A∈D}=⋃ j,F j ⁻¹' D := by ext A; simp
  unfold eigenlineWindowFailures
  rw [he indexedRightEigenpair,he indexedLeftEigenpair]
  exact (MeasurableSet.iUnion (fun j ↦ (measurable_indexedRightEigenpair j) (hU.prod hS.compl))).union
    (MeasurableSet.iUnion (fun j ↦ (measurable_indexedLeftEigenpair j) (hU.prod hS.compl)))

theorem indexedRightEigenpairCountingMeasure_unfolded
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    indexedEigenpairCountingMeasure μ indexedRightEigenpair
      (((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B)×ˢuniv)=
      ∫⁻ A,(scaledBandWindowCount s z B A:ℝ≥0∞) ∂μ := by
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  have hU : MeasurableSet U := (measurable_id.sub_const z |>.const_mul (s:ℂ)) hB
  rw [← lintegral_indexedEigenpairCount_eq μ _ measurable_indexedRightEigenpair (hU.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro A
  rw [scaledBandWindowCount_eq_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (s:ℂ)*(orderedEigenvalues A j-z)∈B
  · have hP : indexedRightEigenpair j A∈U×ˢ(univ : Set (BandMatrix W L)) := ⟨h,mem_univ _⟩
    rw [indicator_of_mem hP,indicator_of_mem h,Pi.one_apply,Pi.one_apply,Nat.cast_one]
  · have hP : indexedRightEigenpair j A∉U×ˢ(univ : Set (BandMatrix W L)) := fun hp ↦ h hp.1
    rw [indicator_of_notMem hP,indicator_of_notMem h,Nat.cast_zero]

theorem indexedLeftEigenpairCountingMeasure_prod_univ
    (μ : Measure (BandMatrix W L)) {U : Set ℂ} (hU : MeasurableSet U) :
    indexedEigenpairCountingMeasure μ indexedLeftEigenpair (U×ˢuniv)=
      indexedEigenpairCountingMeasure μ indexedRightEigenpair (U×ˢuniv) := by
  rw [← lintegral_indexedEigenpairCount_eq _ _ measurable_indexedLeftEigenpair (hU.prod MeasurableSet.univ),
    ← lintegral_indexedEigenpairCount_eq _ _ measurable_indexedRightEigenpair (hU.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro A
  let f : ℂ → ℝ≥0∞ := U.indicator (1:ℂ→ℝ≥0∞)
  have hP (p : EigenpairMark W L) :
      (U×ˢ(univ : Set (BandMatrix W L))).indicator (1:EigenpairMark W L→ℝ≥0∞) p=f p.1 := by
    by_cases hp : p.1∈U
    · rw [indicator_of_mem (show p∈U×ˢuniv from ⟨hp,mem_univ _⟩),Pi.one_apply,
        show f p.1=1 by simp [f,hp]]
    · rw [indicator_of_notMem (fun h ↦ hp h.1),show f p.1=0 by simp [f,hp]]
  simp_rw [hP]
  change (∑ j,f (conj (orderedEigenvalues Aᴴ j)))=∑ j,f (orderedEigenvalues A j)
  rw [sum_orderedEigenvalues_adjoint A (fun w ↦ f (conj w))]
  simp only [starRingEnd_apply,star_star]

theorem measureReal_eigenlineWindowFailures_le
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} {S : Set (BandMatrix W L)} (hB : MeasurableSet B) (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0≤ε)
    (hR : let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
      indexedEigenpairCountingMeasure μ indexedRightEigenpair (U×ˢSᶜ)≤
        ENNReal.ofReal ε*indexedEigenpairCountingMeasure μ indexedRightEigenpair (U×ˢuniv))
    (hL : let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
      indexedEigenpairCountingMeasure μ indexedLeftEigenpair (U×ˢSᶜ)≤
        ENNReal.ofReal ε*indexedEigenpairCountingMeasure μ indexedLeftEigenpair (U×ˢuniv)) :
    μ.real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) S)≤
      2*ε*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ) := by
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  let M := ∫⁻ A,(scaledBandWindowCount s z B A:ℝ≥0∞) ∂μ
  have hU : MeasurableSet U := (measurable_id.sub_const z |>.const_mul (s:ℂ)) hB
  have hD := hU.prod hS.compl
  have hUpper : μ (eigenlineWindowFailures U S)≤ENNReal.ofReal ε*M+ENNReal.ofReal ε*M := by
    have hRight := indexedRightEigenpairCountingMeasure_unfolded μ s z hB
    have hLeft := indexedLeftEigenpairCountingMeasure_prod_univ μ hU
    change indexedEigenpairCountingMeasure μ indexedRightEigenpair (U×ˢuniv)=M at hRight
    change indexedEigenpairCountingMeasure μ indexedRightEigenpair (U×ˢSᶜ)≤_ at hR
    change indexedEigenpairCountingMeasure μ indexedLeftEigenpair (U×ˢSᶜ)≤_ at hL
    rw [hRight] at hR
    rw [hLeft,hRight] at hL
    apply (measure_union_le _ _).trans
    exact add_le_add ((measure_exists_indexedEigenpair_le_count μ _ measurable_indexedRightEigenpair hD).trans hR)
      ((measure_exists_indexedEigenpair_le_count μ _ measurable_indexedLeftEigenpair hD).trans hL)
  have hM := integral_scaledBandWindowCount_eq_lintegral_toReal μ s z hB
  have hFin : ENNReal.ofReal ε*M≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.1
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,hFin⟩) hUpper
  rw [ENNReal.toReal_add hFin hFin,ENNReal.toReal_mul,ENNReal.toReal_ofReal hε,← hM.2] at h
  exact h.trans_eq (by ring)

end NHBandPoisson
