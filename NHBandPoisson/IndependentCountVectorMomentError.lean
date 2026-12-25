module

public import NHBandPoisson.PoissonRateVariation
public import NHBandPoisson.OpenBoxPoissonErrors

/-! Replace one-hit probabilities by the mean intensities and
multiple-hit moments appearing in the Gaussian path estimates. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def countVectorTotal (k : I→ℕ) : ℕ := ∑ i,k i

theorem countVectorTotal_le_one_iff (k : I→ℕ) :
    countVectorTotal k≤1 ↔ k∈atMostOneCountSupport I := by
  classical
  unfold countVectorTotal atMostOneCountSupport
  rw [Set.mem_insert_iff,Set.mem_range]
  constructor
  · intro h
    by_cases h₀ : ∃ i,k i≠0
    · obtain ⟨i,hi⟩ := h₀
      have h₁ : k i≤∑ j,k j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hki : k i=1 := by omega
      have hs := Finset.sum_erase_add Finset.univ k (Finset.mem_univ i)
      have hRest : (∑ j∈Finset.univ.erase i,k j)=0 := by omega
      refine Or.inr ⟨i,funext fun j ↦ ?_⟩
      by_cases hj : j=i
      · subst j
        rw [unitCountVector_apply_self,hki]
      · have hm : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
        have hkj : k j≤∑ l∈Finset.univ.erase i,k l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
        rw [unitCountVector_apply_of_ne hj]
        omega
    · exact Or.inl (funext fun i ↦ by
        change k i=0
        by_contra hne
        exact h₀ ⟨i,hne⟩)
  · rintro (rfl|⟨i,rfl⟩)
    · simp
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact unitCountVector_apply_of_ne hj
      · simp

theorem mem_atMostOneCountSupport_compl_iff (k : I→ℕ) :
    k∈(atMostOneCountSupport I)ᶜ ↔ (2:ℝ)≤(countVectorTotal k:ℝ) := by
  rw [Set.mem_compl_iff,← countVectorTotal_le_one_iff]
  have h : ¬countVectorTotal k≤1 ↔ 2≤countVectorTotal k := by omega
  rw [h]
  norm_cast

/-- Expected coordinate count for one box. -/
noncomputable def countVectorCoordinateMean (μ : Measure (I→ℕ)) (i : I) : ℝ :=
  ∫ k,(k i:ℝ) ∂μ

/-- Expected total count contributed by boxes with two or more hits. -/
noncomputable def expectedCountVectorMultipleHit (μ : Measure (I→ℕ)) : ℝ :=
  ∫ k,multipleHitCount (countVectorTotal k:ℝ) ∂μ

private theorem countVectorCoordinateMean_sub_unit_mass (μ : Measure (I→ℕ)) [IsFiniteMeasure μ]
    (i : I) (hi : Integrable (fun k : I→ℕ ↦ (k i:ℝ)) μ) :
    countVectorCoordinateMean μ i-μ.real {unitCountVector i}=
      ∫ k in (atMostOneCountSupport I)ᶜ,(k i:ℝ) ∂μ := by
  let S : Set (I→ℕ) := {unitCountVector i}
  let B := (atMostOneCountSupport I)ᶜ
  have hS : MeasurableSet S := measurableSet_singleton _
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hSi : Integrable (S.indicator (1:(I→ℕ)→ℝ)) μ := (integrable_const _).indicator hS
  change (∫ k,(k i:ℝ) ∂μ)-μ.real S=∫ k in B,(k i:ℝ) ∂μ
  rw [← integral_indicator_one hS,← integral_sub hi hSi,← integral_indicator hB]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change (k i:ℝ)-S.indicator (1:(I→ℕ)→ℝ) k=B.indicator (fun x ↦ (x i:ℝ)) k
  by_cases hk : k∈B
  · have hks : k∉S := by
      intro he
      have he' : k=unitCountVector i := mem_singleton_iff.mp he
      subst k
      exact hk (mem_insert_of_mem _ (mem_range_self _))
    rw [Set.indicator_of_mem hk,Set.indicator_of_notMem hks,sub_zero]
  · have hGood : k∈atMostOneCountSupport I := not_not.mp hk
    rw [Set.indicator_of_notMem hk]
    change k=0 ∨ k∈range unitCountVector at hGood
    rcases hGood with rfl|⟨j,rfl⟩
    · have hn : (0:I→ℕ)∉S := fun h ↦ (unitCountVector_ne_zero i) (mem_singleton_iff.mp h).symm
      rw [Set.indicator_of_notMem hn]
      simp
    · by_cases hj : j=i
      · subst j
        rw [Set.indicator_of_mem (show unitCountVector i∈S from mem_singleton _) (1:(I→ℕ)→ℝ)]
        simp
      · have hn : unitCountVector j∉S := fun h ↦ hj (unitCountVector_injective (mem_singleton_iff.mp h))
        rw [Set.indicator_of_notMem hn,unitCountVector_apply_of_ne (Ne.symm hj)]
        simp

set_option maxHeartbeats 950000 in
theorem countVectorMoment_bounds (μ : Measure (I→ℕ)) [IsProbabilityMeasure μ]
    (hI : ∀ i,Integrable (fun k : I→ℕ ↦ (k i:ℝ)) μ) :
    (∀ i,μ.real {unitCountVector i}≤countVectorCoordinateMean μ i) ∧
    (∑ i,(countVectorCoordinateMean μ i-μ.real {unitCountVector i}))=
      expectedCountVectorMultipleHit μ ∧
    μ.real (atMostOneCountSupport I)ᶜ≤expectedCountVectorMultipleHit μ := by
  let B := (atMostOneCountSupport I)ᶜ
  let T (k : I→ℕ) := (countVectorTotal k:ℝ)
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hM (i : I) := countVectorCoordinateMean_sub_unit_mass μ i (hI i)
  have he (k : I→ℕ) : multipleHitCount (T k)=B.indicator T k := by
    unfold multipleHitCount
    by_cases hk : k∈B
    · rw [ite_eq_left ((mem_atMostOneCountSupport_compl_iff k).mp hk),Set.indicator_of_mem hk]
    · rw [ite_eq_right (fun h ↦ hk ((mem_atMostOneCountSupport_compl_iff k).mpr h)),Set.indicator_of_notMem hk]
  have hTi : Integrable T μ := by
    change Integrable (fun k : I→ℕ ↦ ((∑ i,k i:ℕ):ℝ)) μ
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ ↦ hI i)
  refine ⟨fun i ↦ sub_nonneg.mp ((hM i).symm ▸ integral_nonneg (fun _ ↦ Nat.cast_nonneg _)),?_,?_⟩
  · simp_rw [hM]
    rw [← integral_finsetSum _ (fun i _ ↦ (hI i).integrableOn)]
    have hEq : (fun k : I→ℕ ↦ ∑ i,(k i:ℝ))=T := by funext k; simp only [T,countVectorTotal,Nat.cast_sum]
    rw [hEq]
    change (∫ k in B,T k ∂μ)=∫ k,multipleHitCount (T k) ∂μ
    rw [← integral_indicator hB]
    exact integral_congr_ae (ae_of_all _ fun k ↦ (he k).symm)
  · change μ.real B≤∫ k,multipleHitCount (T k) ∂μ
    simp_rw [he]
    rw [← integral_indicator_one hB]
    apply integral_mono ((integrable_const _).indicator hB) (hTi.indicator hB)
    intro k
    by_cases hk : k∈B
    · rw [Set.indicator_of_mem hk,Set.indicator_of_mem hk]
      change (1:ℝ)≤T k
      exact (by norm_num : (1:ℝ)≤2).trans ((mem_atMostOneCountSupport_compl_iff k).mp hk)
    · rw [Set.indicator_of_notMem hk,Set.indicator_of_notMem hk]

set_option maxHeartbeats 1300000 in
/-- Error for finite independent arrays in terms of box first moments,
multiple-hit moments, and the mismatch from the target intensities. -/
theorem abs_independentCountVectorSum_sub_targetPoisson_le_of_moments
    (μ : J→Measure (I→ℕ)) [∀ j,IsProbabilityMeasure (μ j)]
    (hI : ∀ j i,Integrable (fun k : I→ℕ ↦ (k i:ℝ)) (μ j))
    (ν : I→ℝ≥0) (S : Set (I→ℕ)) :
    |((Measure.pi μ).map sumCountVectors).real S-(poissonCountVectorLaw ν).real S|≤
      (∑ j,(∑ i,countVectorCoordinateMean (μ j) i)^2)+
        2*(∑ j,expectedCountVectorMultipleHit (μ j))+
        ∑ i,|(∑ j,countVectorCoordinateMean (μ j) i)-(ν i:ℝ)| := by
  let p (j : J) (i : I) := (μ j).real {unitCountVector i}
  let m (j : J) (i : I) := countVectorCoordinateMean (μ j) i
  let e (j : J) := expectedCountVectorMultipleHit (μ j)
  let B := (atMostOneCountSupport I)ᶜ
  have hB (j : J) := countVectorMoment_bounds (μ j) (hI j)
  have hp (j : J) (i : I) : p j i≤m j i := (hB j).1 i
  have hp₀ (j : J) (i : I) : 0≤p j i := measureReal_nonneg
  have hR (i : I) : |(∑ j,p j i)-(ν i:ℝ)|≤
      (∑ j,(m j i-p j i))+|(∑ j,m j i)-(ν i:ℝ)| := by
    apply (abs_sub_le _ (∑ j,m j i) _).trans_eq
    have hm : (∑ j,p j i)≤∑ j,m j i := Finset.sum_le_sum fun j _ ↦ hp j i
    rw [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub,Finset.sum_sub_distrib]
  have hRates : (∑ i,|(∑ j,p j i)-(ν i:ℝ)|)≤
      (∑ j,e j)+∑ i,|(∑ j,m j i)-(ν i:ℝ)| := by
    refine (Finset.sum_le_sum (fun i _ ↦ hR i)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (hB j).2.1
  have hBox : (∑ j,((μ j).real B+(∑ i,p j i)^2))≤
      (∑ j,e j)+(∑ j,(∑ i,m j i)^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact add_le_add (hB j).2.2 (pow_le_pow_left₀
      (Finset.sum_nonneg fun i _ ↦ hp₀ j i) (Finset.sum_le_sum fun i _ ↦ hp j i) 2)
  have h := abs_independentCountVectorSum_sub_targetPoisson_le μ ν S
  simp only [NNReal.coe_sum] at h
  change _≤(∑ j,((μ j).real B+(∑ i,p j i)^2))+
    ∑ i,|(∑ j,p j i)-(ν i:ℝ)| at h
  exact (h.trans (add_le_add hBox hRates)).trans_eq (by unfold m e; ring)

end NHBandPoisson
