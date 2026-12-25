module

public import NHBandPoisson.RecenteredWindowConfigurationLaw
public import NHBandPoisson.TranslatedBorelWindowMatchingLimit

/-! The recentered restrictions in separated moving windows converge
jointly to independent finite planar Poisson configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson

universe u

def BulkSeparatedWindowPointProcessLimit (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    [∀ W L,IsProbabilityMeasure (μ W L)] : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (K : ℝ), 0≤K →
        ∀ (hB : ∀ i,MeasurableSet (B i)) (hBK : ∀ i,B i⊆closedBall (0:ℂ) K),
        ∀ (a : ℕ → I → ℂ) (R : ℕ → ℝ),(∀ n,0<R n) →
          (∀ n i,K+‖a n i‖<R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
          (∀ᶠ n in atTop,∀ i j,i≠j →
            volume (translatedWindow (a n i) (B i)∩translatedWindow (a n j) (B j))=0) →
          ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
            Tendsto (fun n ↦
              let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              recenteredBandWindowFamilyLaw (μ (W n) (L n)) s (z n) hB (a n))
              atTop (𝓝 (independentPlanarWindowFamilyLaw B (fun i ↦ isBounded_closedBall.subset (hBK i))))

set_option maxHeartbeats 2000000 in
theorem bulkSeparatedWindowPointProcessLimit_of_matching
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hMatching : BulkTranslatedBorelWindowMatching.{u} μ) :
    BulkSeparatedWindowPointProcessLimit.{u} μ := by
  classical
  intro δ hδ hδ' W L hW hL hN hScale I _ B K hK hB hBK a R hR hBounds hGrowth hDis z hz
  let U n i := translatedWindow (a n i) (B i)
  have hU n i : MeasurableSet (U n i) := measurableSet_translatedWindow _ (hB i)
  have hBb (i : I) : Bornology.IsBounded (B i) := isBounded_closedBall.subset (hBK i)
  have hKChoose (n : ℕ) := exists_nat_gt (2*R n)
  choose k hk using hKChoose
  have hUk n i : U n i ⊆ ball (0:ℂ) (k n:ℝ) :=
    (translatedWindow_subset_closedBall (hBK i) le_rfl).trans
      (closedBall_subset_ball ((hBounds n i).trans (by linarith only [hR n,hk n])))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(16*(‖F‖+1))
  have hη : 0<η := by unfold η; positivity
  let V := ∑ i,volume.real (B i)
  have hV : 0≤V := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  obtain ⟨M,hM⟩ := exists_nat_gt (V/η)
  have hVM : V/((M:ℝ)+1)≤η := by
    have h := (div_lt_iff₀ hη).mp hM
    apply (div_le_iff₀ (by positivity : 0<(M:ℝ)+1)).mpr
    linarith only [h,hη.le]
  obtain ⟨r,hr,hClose⟩ := exists_matching_displacement_for_continuousFamilyTest
    F.toContinuousMap M hK (show 0<ε/2 by positivity)
  have hMatch := hMatching δ hδ hδ' W L hW hL hN hScale I B K hB hBK a R hR hBounds hGrowth k hk r hr η hη
  filter_upwards [hMatch,hDis] with n hn hDisN
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let P := μ (W n) (L n)
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z n)
  let p (A : BandMatrix (W n) (L n)) (i : I) := windowState (U n i) (X A)
  let q (y : PlanarPoissonSample.State) (i : I) := PlanarPoissonSample.boundedWindowState (k n) (U n i) y
  let T (i : I) (w : ℂ) := w-a n i
  have hT (i : I) : Isometry (T i) := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (x-a n i) (y-a n i) = dist x y
    rw [dist_eq_norm,dist_eq_norm,show x-a n i-(y-a n i)=x-y by abel]
  let p' (A : BandMatrix (W n) (L n)) i := recenteredBandWindowState s (z n) B (a n) A i
  let q' (y : PlanarPoissonSample.State) i := recenteredPoissonWindowState (k n) B (a n) y i
  let f (A : BandMatrix (W n) (L n)) := F (fun i ↦ configuration (p' A i))
  let g (y : PlanarPoissonSample.State) := F (fun i ↦ configuration (q' y i))
  have hfG : Measurable (fun A i ↦ configuration (p' A i)) :=
    Measurable.of_eval fun i ↦ continuous_configuration.measurable.comp
      (measurable_recenteredBandWindowState s (z n) hB (a n) i)
  have hgG : Measurable (fun y i ↦ configuration (q' y i)) :=
    Measurable.of_eval fun i ↦ continuous_configuration.measurable.comp
      (measurable_recenteredPoissonWindowState (k n) hB (a n) i)
  have hPLaw := map_law_recenteredPoissonWindowState (k n) (a n) hB hBb (hUk n) hDisN
  obtain ⟨γ,hγp,hγq,hGood⟩ := hn (z n) (hz n)
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (hγp.symm ▸ inferInstanceAs (IsProbabilityMeasure P))
  let Good : Set (BandMatrix (W n) (L n) × PlanarPoissonSample.State) := {xy | ∀ i,MatchesWithin r (p xy.1 i) (q xy.2 i)}
  have hGoodM : MeasurableSet Good := by
    change MeasurableSet {xy : BandMatrix (W n) (L n) × PlanarPoissonSample.State | ∀ i,
       MatchesWithin r (p xy.1 i) (q xy.2 i)}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact ((((measurable_windowState (hU n i)).comp (measurable_unfoldedRingEigenvalues s (z n))).comp
      measurable_fst).prodMk ((PlanarPoissonSample.measurable_boundedWindowState (k n) (hU n i)).comp
      measurable_snd)) (measurableSet_matchesWithin r)
  let Large (i : I) := {y : PlanarPoissonSample.State | M < (q y i).1}
  let Cap := ⋃ i,Large i
  have hCapM : MeasurableSet Cap := MeasurableSet.iUnion fun i ↦
    measurableSet_lt measurable_const (measurable_fst.comp
      (PlanarPoissonSample.measurable_boundedWindowState (k n) (hU n i)))
  have hCap : PlanarPoissonSample.law.real Cap ≤ η := by
    refine (measureReal_iUnion_fintype_le Large).trans ?_
    calc
      _ ≤ ∑ i,volume.real (B i)/((M:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro i _
        have h := PlanarPoissonSample.measureReal_boundedWindowState_count_exceeds (k n) M (hU n i) (hUk n i)
        change PlanarPoissonSample.law.real (Large i)≤volume.real (U n i)/((M:ℝ)+1) at h
        simpa only [U,measureReal_def,volume_translatedWindow _ (hB _)] using h
      _ ≤ η := by rw [← Finset.sum_div]; exact hVM
  let Bad := Goodᶜ ∪ (Prod.snd ⁻¹' Cap)
  have hBadM : MeasurableSet Bad := hGoodM.compl.union (measurable_snd hCapM)
  have hBad : γ.real Bad ≤ 2*η := by
    refine (measureReal_union_le _ _).trans ?_
    have hCom : γ.real Goodᶜ = 1-γ.real Good := by rw [measureReal_compl hGoodM,probReal_univ]
    have hPull : γ.real (Prod.snd ⁻¹' Cap) = PlanarPoissonSample.law.real Cap := by
      rw [← hγq,measureReal_def,measureReal_def,Measure.map_apply measurable_snd hCapM]
    have hGood' : 1-η≤γ.real Good := hGood
    rw [hCom,hPull]
    linarith only [hGood',hCap]
  have hAgree (xy : BandMatrix (W n) (L n) × PlanarPoissonSample.State) (hxy : xy∉Bad) :
      |f xy.1-g xy.2| ≤ ε/2 := by
    have hm : xy∈Good := by by_contra hn; exact hxy (Or.inl hn)
    have hM' (i : I) : (q xy.2 i).1 ≤ M := by
      apply le_of_not_gt
      intro hn
      exact hxy (Or.inr (mem_iUnion.mpr ⟨i,hn⟩))
    have hpM (i : I) : (p' xy.1 i).1≤M := by
      obtain ⟨e,_⟩ := hm i
      have hEq : (p xy.1 i).1=(q xy.2 i).1 := by simpa using Fintype.card_congr e
      exact hEq.trans_le (hM' i)
    have hpK (i : I) (j : ℕ) (hj : j∈Finset.range (p' xy.1 i).1) :
        (p' xy.1 i).2 j∈closedBall (0:ℂ) K := by
      have hj' := windowState_activeMarks_mem (hU n i) (X xy.1) j hj
      change (p xy.1 i).2 j ∈ translatedWindow (a n i) (B i) at hj'
      rw [translatedWindow_eq_preimage] at hj' 
      exact hBK i hj'
    have hqK (i : I) (j : ℕ) (hj : j∈Finset.range (q' xy.2 i).1) :
        (q' xy.2 i).2 j∈closedBall (0:ℂ) K := by
      have hj' := PlanarPoissonSample.boundedWindowState_activeMarks_mem (k n) (hU n i) (hUk n i) xy.2 j hj
      change (q xy.2 i).2 j ∈ translatedWindow (a n i) (B i) at hj'
      rw [translatedWindow_eq_preimage] at hj' 
      exact hBK i hj'
    exact (hClose (p' xy.1) (q' xy.2) hpM hpK hqK
      (fun i ↦ (hm i).mapLocations_of_isometry (hT i))).le
  have hInt := abs_integral_sub_le_of_coupling γ (F.continuous.measurable.comp hfG)
    (F.continuous.measurable.comp hgG) (show 0≤ε/2 by positivity) (fun _ ↦ F.norm_coe_le_norm _)
    (fun _ ↦ F.norm_coe_le_norm _) hBadM hAgree
  rw [hγp,hγq] at hInt
  have hPi : (∫ x,F x ∂independentPlanarWindowFamilyLaw B hBb)=∫ y,g y ∂PlanarPoissonSample.law := by
    rw [← hPLaw,integral_map hgG.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  change dist (∫ x,F x ∂P.map (fun A i ↦ configuration (p' A i)))
    (∫ x,F x ∂independentPlanarWindowFamilyLaw B hBb)<ε
  rw [Real.dist_eq,hPi,integral_map hfG.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  refine hInt.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hBad (by positivity))).trans_lt ?_)
  have hηEq : 16*(‖F‖+1)*η=ε := by unfold η; field_simp
  nlinarith only [hηEq,hη.le,hε,mul_nonneg (norm_nonneg F) hη.le]

end NHBandPoisson
