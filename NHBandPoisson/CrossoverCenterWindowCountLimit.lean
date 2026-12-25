module

public import NHBandPoisson.CrossoverCenterFactorialWindowLimit
public import NHBandPoisson.CrossoverCenterWindowExponential
public import NHBandPoisson.CrossoverBandMixedFactorialCounts
public import NHBandPoisson.CrossoverCountMomentConvergence
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! Total-variation convergence of the critical counts on any finite
disjoint family of bounded microscopic windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem tvDist_tendsto_zero_of_discreteProbability_tendsto
    {Y : Type*} [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [TopologicalSpace Y] [DiscreteTopology Y]
    (μ : ℕ→ProbabilityMeasure Y) (ν : ProbabilityMeasure Y) (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n ↦ tvDist (μ n:Measure Y) (ν:Measure Y)) atTop (𝓝 0) := by
  let D (ρ : Measure Y) (x : Y) := ρ {x}
  have hDensity (ρ : Measure Y) : Measure.count.withDensity (D ρ)=ρ := by
    rw [count_withDensity]
    exact Measure.sum_smul_dirac ρ
  have hMass (ρ : ProbabilityMeasure Y) : ∫⁻ x,D (ρ : Measure Y) x ∂Measure.count=1 := by
    have h := withDensity_apply (μ:=Measure.count) (D (ρ:Measure Y)) MeasurableSet.univ
    rw [Measure.restrict_univ,hDensity,measure_univ] at h
    exact h.symm
  have hPt (x : Y) : Tendsto (fun n ↦ D (μ n:Measure Y) x) atTop (𝓝 (D (ν:Measure Y) x)) := by
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (by rw [IsClopen.frontier_eq (isClopen_discrete {x}),measure_empty])
  have hTV := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one (Measure.count : Measure Y)
    (fun n ↦ D (μ n:Measure Y)) (D (ν:Measure Y)) (fun _ ↦ Measurable.of_discrete)
    Measurable.of_discrete (fun n ↦ hMass (μ n)) (hMass ν) (.of_forall hPt)
  simpa only [hDensity] using hTV

theorem scaledBandWindowCount_le_crossoverCenterDiskCount (l k : ℕ)
    {r : ℝ} (_hr : 0<r) {D : Set ℂ} (hD : D⊆closedBall 0 r) (A : BandMatrix (1+k) (l+1)) :
    scaledBandWindowCount (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) 0 D A ≤
      eigenvalueCountIn A (crossoverCenterMicroscopicDisk l k r) := by
  classical
  unfold scaledBandWindowCount finitePointWindowCount eigenvalueCountIn
  apply Finset.card_le_card
  intro j hj
  have hs : 0<Real.sqrt ((l+1:ℝ)*(1+k:ℕ)) := Real.sqrt_pos.mpr (by positivity)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,sub_zero] at hj
  have h := hD hj
  rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le] at h
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_⟩
  change orderedEigenvalues A j∈closedBall 0 (r*(Real.sqrt (((l+1:ℕ):ℝ)*(k+1:ℝ)))⁻¹)
  rw [mem_closedBall,dist_zero_right,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm,add_comm] using h

private theorem exists_tendsto_crossoverCenter_factorialIntensity_window
    (m : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {E : Set (Fin m→ℂ)} (hE : MeasurableSet E) (hB : Bornology.IsBounded E) :
    ∃ q : ℝ,Tendsto (fun n ↦ bandSpectralFactorialIntensity (matrixLaw (W n) (l n+1)) m
      (Real.sqrt ((l n+1:ℝ)*(W n:ℝ))) 0 E) atTop (𝓝 (ENNReal.ofReal q)) := by
  cases m with
  | succ m =>
    exact ⟨_,tendsto_crossoverCenterMicroscopicFactorialIntensity_apply m l W hl hW hτ hRatio hE hB⟩
  | zero =>
    let x : Fin 0→ℂ := fun i ↦ Fin.elim0 i
    by_cases hx : x∈E
    · have hAll : E=univ := by
        ext y
        simp only [mem_univ,iff_true]
        exact (Subsingleton.elim x y) ▸ hx
      rw [hAll]
      refine ⟨1,?_⟩
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [bandSpectralFactorialIntensity_univ]
      simp
    · have hEmpty : E=∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ((Subsingleton.elim y x) ▸ hy)
      rw [hEmpty]
      exact ⟨0,by simp⟩

set_option maxHeartbeats 10000000 in
theorem exists_crossoverCenterWindowCountLimit
    {I : Type*} [Fintype I]
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ r : ℝ} (hτ : 0<τ) (hr : 0<r)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (D : I→Set ℂ) (hD : ∀ i,MeasurableSet (D i)) (hBound : ∀ i,D i⊆closedBall 0 r)
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    let W n := 1+k n
    let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℝ))
    ∃ ν : ProbabilityMeasure (I→ℕ),
      Tendsto (fun n ↦ tvDist (scaledBandWindowCountVectorLaw (matrixLaw (W n) (l n+1)) (s n) 0 D)
        (ν:Measure (I→ℕ))) atTop (𝓝 0) := by
  classical
  intro W s
  let V := I→ℕ
  let f n (A : BandMatrix (W n) (l n+1)) (i : I) := scaledBandWindowCount (s n) 0 (D i) A
  let μ (n : ℕ) : ProbabilityMeasure V :=
    ⟨scaledBandWindowCountVectorLaw (matrixLaw (W n) (l n+1)) (s n) 0 D,
      isProbabilityMeasure_scaledBandWindowCountVectorLaw (matrixLaw (W n) (l n+1)) (s n) 0 hD⟩
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk
  let Icard := (Fintype.card I:ℝ)
  have hShape : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) := by
    filter_upwards [hl.eventually_ge_atTop 2,hRatio.eventually_le_const (lt_add_one τ)] with n hln hn
    refine ⟨by omega,?_⟩
    apply (div_le_iff₀ (by positivity : 0<(k n+1:ℝ))).mp
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hn
  obtain ⟨B,hB,H⟩ := proposition17_2_expCount (T:=τ+1) (by positivity) hr
    (show 0≤Icard from Nat.cast_nonneg _) l k hk hShape
  let ψ (x : V) := Real.exp (crossoverCountVectorSize x)
  have hExp (n : ℕ) : (∫⁻ x,ENNReal.ofReal (ψ x) ∂(μ n:Measure V))≤ENNReal.ofReal B.toReal := by
    rw [ENNReal.ofReal_toReal hB]
    let E := crossoverCenterMicroscopicDisk (l n) (k n) r
    have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
    have hF : Measurable (f n) := measurable_scaledBandWindowCountVector (s n) 0 hD
    change (∫⁻ x,ENNReal.ofReal (ψ x) ∂(matrixLaw (W n) (l n+1)).map (f n))≤B
    rw [lintegral_map Measurable.of_discrete hF]
    refine (lintegral_mono fun A ↦ ?_).trans (H n E hE subset_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold crossoverCountVectorSize
    have hCnt (i : I) : (f n A i:ℝ)≤(eigenvalueCountIn A E:ℝ) :=
      Nat.cast_le.mpr (scaledBandWindowCount_le_crossoverCenterDiskCount (l n) (k n) hr (hBound i) A)
    exact (Finset.sum_le_sum fun i _ ↦ hCnt i).trans_eq (by simp [Icard,nsmul_eq_mul])
  have hM (p : V) : ∃ q : ℝ,
      Tendsto (fun n ↦ ∫ x,crossoverMixedCountFactorial p x ∂(μ n:Measure V)) atTop (𝓝 q) := by
    let N := ∑ i,p i
    let E := crossoverWindowFactorialTest p D
    have hE : MeasurableSet E := measurableSet_crossoverWindowFactorialTest p D hD
    have hEB : Bornology.IsBounded E := isBounded_closedBall.subset (fun ξ hξ ↦ by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr.le]
      intro j
      simpa only [mem_closedBall,dist_zero_right] using hBound _ (hξ j))
    obtain ⟨q,hq⟩ := exists_tendsto_crossoverCenter_factorialIntensity_window N l W hl hWidth hτ hRatio hE hEB
    have he (n : ℕ) : Integrable ψ (μ n:Measure V) :=
      (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
        (.of_forall fun _ ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hExp n))
    have hI (n : ℕ) : Integrable (crossoverMixedCountFactorial p) (μ n:Measure V) := by
      apply integrable_crossoverMixedCountFactorial_of_exp _ (a:=1) zero_lt_one
      simpa only [ψ,one_mul] using he n
    refine ⟨max q 0,?_⟩
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hq
    rw [ENNReal.toReal_ofReal'] at h
    refine h.congr fun n ↦ ?_
    have hSource := lintegral_scaledBandWindowCountVectorLaw_mixedFactorial (matrixLaw (W n) (l n+1))
      (s n) 0 p D hD hDis
    change (∫⁻ x,ENNReal.ofReal (crossoverMixedCountFactorial p x) ∂(μ n:Measure V)) =
      bandSpectralFactorialIntensity (matrixLaw (W n) (l n+1)) N (s n) 0 E at hSource
    have hInt := ofReal_integral_eq_lintegral_ofReal (hI n) (.of_forall fun x ↦ by
      unfold crossoverMixedCountFactorial
      positivity)
    dsimp only [Function.comp_def]
    rw [← hSource,← hInt,ENNReal.toReal_ofReal]
    exact integral_nonneg fun x ↦ by unfold crossoverMixedCountFactorial; positivity
  choose F hF using hM
  obtain ⟨ν,hν,_,_⟩ := exists_crossoverCountLimit_of_factorialMomentLimits μ (a:=1) zero_lt_one
    ENNReal.toReal_nonneg (fun n ↦ by simpa only [one_mul,ψ] using hExp n) F hF
  exact ⟨ν,tvDist_tendsto_zero_of_discreteProbability_tendsto μ ν hν⟩

end NHBandPoisson
