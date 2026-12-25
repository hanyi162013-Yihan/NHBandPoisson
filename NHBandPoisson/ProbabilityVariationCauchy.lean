module

public import NHBandPoisson.RingWindowMarkTotalVariation

/-! A probability sequence that is uniformly Cauchy on measurable sets
has a probability limit in total variation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_probabilityMeasure_tvDist_tendsto_zero_of_uniformCauchy
    {X : Type*} [MeasurableSpace X] (μ : ℕ→Measure X) [∀ n,IsProbabilityMeasure (μ n)]
    (h : ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ m≥N,∀ A : Set X,MeasurableSet A →
      |(μ n).real A-(μ m).real A|<ε) :
    ∃ ν : ProbabilityMeasure X,Tendsto (fun n ↦ tvDist (μ n) (ν:Measure X)) atTop (𝓝 0) := by
  classical
  have hLim (A : Set X) (hA : MeasurableSet A) :
      ∃ v : ℝ,Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N,fun n hn m hm ↦ by simpa only [Real.dist_eq] using hN n hn m hm A hA⟩
  choose v hv using hLim
  have hv₀ (A : Set X) (hA : MeasurableSet A) : 0≤v A hA :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hv A hA) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hClose (ε : ℝ) (hε : 0<ε) :
      ∃ N : ℕ,∀ n≥N,∀ A : Set X,∀ hA : MeasurableSet A,|(μ n).real A-v A hA|≤ε := by
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun n hn A hA ↦ ?_⟩
    have ht : Tendsto (fun m ↦ |(μ n).real A-(μ m).real A|) atTop (𝓝 |(μ n).real A-v A hA|) :=
      (tendsto_const_nhds.sub (hv A hA)).abs
    exact le_of_tendsto ht ((eventually_ge_atTop N).mono fun m hm ↦ (hN n hn m hm A hA).le)
  have hEmpty : v ∅ MeasurableSet.empty=0 :=
    tendsto_nhds_unique (hv ∅ MeasurableSet.empty) (by simp)
  have hUniv : v univ MeasurableSet.univ=1 :=
    tendsto_nhds_unique (hv univ MeasurableSet.univ) (by simp [Measure.real])
  let q (A : Set X) (hA : MeasurableSet A) := ENNReal.ofReal (v A hA)
  have hQ0 : q ∅ MeasurableSet.empty=0 := by simp [q,hEmpty]
  have hQAdd ⦃f : ℕ→Set X⦄ (hf : ∀ i,MeasurableSet (f i))
      (hd : Pairwise (Disjoint on f)) :
      q (⋃ i,f i) (MeasurableSet.iUnion hf)=∑' i,q (f i) (hf i) := by
    let F (j : ℕ) := ⋃ i∈Finset.range j,f i
    let A := ⋃ i,f i
    have hF (j : ℕ) : MeasurableSet (F j) := MeasurableSet.biUnion (Finset.range j).countable_toSet (fun i _ ↦ hf i)
    have hA : MeasurableSet A := MeasurableSet.iUnion hf
    have hSum (j : ℕ) : v (F j) (hF j)=∑ i∈Finset.range j,v (f i) (hf i) := by
      apply tendsto_nhds_unique (hv (F j) (hF j))
      refine (tendsto_finsetSum _ fun i _ ↦ hv (f i) (hf i)).congr fun n ↦ ?_
      unfold F Measure.real
      rw [measure_biUnion_finset (fun u _ w _ hne ↦ hd hne) (fun i _ ↦ hf i),
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    have hFmono : Monotone F := by
      intro n m hnm
      exact iUnion₂_mono' fun i hi ↦ ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm),subset_rfl⟩
    have hUnion : (⋃ j,F j)=A := by
      ext x
      simp only [F,A,mem_iUnion,Finset.mem_range]
      constructor
      · rintro ⟨j,i,_,hi⟩
        exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,i,Nat.lt_succ_self i,hi⟩
    have hV : Tendsto (fun j ↦ v (F j) (hF j)) atTop (𝓝 (v A hA)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      obtain ⟨N,hN⟩ := hClose (ε/4) (by positivity)
      have hμ := tendsto_measure_iUnion_atTop (μ:=μ N) hFmono
      rw [hUnion] at hμ
      have hμR := (ENNReal.continuousAt_toReal (measure_ne_top (μ N) A)).tendsto.comp hμ
      filter_upwards [(Metric.tendsto_nhds.1 hμR) (ε/4) (by positivity)] with j hj
      change dist ((μ N).real (F j)) ((μ N).real A)<ε/4 at hj
      have h₁ := hN N le_rfl (F j) (hF j)
      have h₂ := hN N le_rfl A hA
      rw [Real.dist_eq] at hj ⊢
      rw [show v (F j) (hF j)-v A hA=
        -((μ N).real (F j)-v (F j) (hF j))+
          (((μ N).real (F j)-(μ N).real A)+((μ N).real A-v A hA)) by ring]
      let a := (μ N).real (F j)-v (F j) (hF j)
      let b := (μ N).real (F j)-(μ N).real A
      let c := (μ N).real A-v A hA
      change |-a+(b+c)|<ε
      calc
        _ ≤ |-a|+|b+c| := abs_add_le _ _
        _ ≤ |a|+(|b|+|c|) := by rw [abs_neg]; exact add_le_add_right (abs_add_le b c) _
        _ < _ := by dsimp only [a,b,c]; linarith only [h₁,h₂,hj,hε]
    have hQ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hV
    have hQ' : Tendsto (fun j ↦ ∑ i∈Finset.range j,q (f i) (hf i)) atTop (𝓝 (q A hA)) := by
      refine hQ.congr fun j ↦ ?_
      change ENNReal.ofReal (v (F j) (hF j))=_
      rw [hSum,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hv₀ (f i) (hf i))]
    exact tendsto_nhds_unique hQ' (ENNReal.tendsto_nat_tsum _)
  let ν := Measure.ofMeasurable q hQ0 hQAdd
  have hν (A : Set X) (hA : MeasurableSet A) : ν.real A=v A hA := by
    rw [Measure.real,Measure.ofMeasurable_apply A hA]
    exact ENNReal.toReal_ofReal (hv₀ A hA)
  let : IsProbabilityMeasure ν := ⟨by rw [Measure.ofMeasurable_apply univ MeasurableSet.univ]; simp [q,hUniv]⟩
  refine ⟨⟨ν,inferInstance⟩,?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N,hN⟩ := hClose (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hBound := tvDist_le_two_mul_of_forall_probReal_sub_le (μ n) ν (ε:=ε/4) (fun A hA ↦ by
    rw [hν A hA]
    exact hN n hn A hA)
  change dist (tvDist (μ n) ν) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg]
  exact hBound.trans_lt (by linarith)

end NHBandPoisson
