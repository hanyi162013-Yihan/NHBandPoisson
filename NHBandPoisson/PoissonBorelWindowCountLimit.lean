module

public import NHBandPoisson.BorelWindowCountCoupling
public import NHBandPoisson.PlanarBorelWindowApproximation
public import NHBandPoisson.PoissonUniformWindowCountVariation

/-! For models with an unfolded area bound, the compact-window count
limit extends to every finite family of bounded Borel windows. -/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal BigOperators symmDiff

namespace NHBandPoisson

theorem exists_windowFamily_compactApproximation {I : Type*} [Fintype I]
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) {R : ℝ}
    (hSub : ∀ i,B i⊆ball (0:ℂ) R) {η : ℝ} (hη : 0<η) :
    ∃ D : I→Set ℂ,(∀ i,IsCompact (D i)) ∧ (∀ i,volume (frontier (D i))=0) ∧
      (∀ i,D i⊆ball (0:ℂ) R) ∧ volume.real (⋃ i,B i∆D i)<η := by
  classical
  let η₀ := η/((Fintype.card I:ℝ)+1)
  have hη₀ : 0<η₀ := by unfold η₀; positivity
  have hF (i : I) : (volume : Measure ℂ) (B i)≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
      (measure_mono ((hSub i).trans ball_subset_closedBall))
  have hApprox (i : I) := exists_compact_areaNullFrontier_symmDiff_lt (hB i) (hF i)
    isOpen_ball (hSub i) (ENNReal.ofReal_ne_zero_iff.mpr hη₀)
  choose D hD hNull hDSub hSmall using hApprox
  refine ⟨D,hD,hNull,hDSub,?_⟩
  refine (measureReal_iUnion_fintype_le (μ:=(volume : Measure ℂ)) (fun i ↦ B i∆D i)).trans_lt ?_
  have hLe : (∑ i,volume.real (B i∆D i))≤∑ _i : I,η₀ := by
    apply Finset.sum_le_sum
    intro i _
    have hi := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hSmall i)) ENNReal.ofReal_ne_top).mpr
      (hSmall i)
    simpa only [measureReal_def,ENNReal.toReal_ofReal hη₀.le] using hi.le
  apply hLe.trans_lt
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold η₀
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0<(Fintype.card I:ℝ)+1)]
  nlinarith

theorem tendstoUniformly_borelWindowCountVectorLaw
    {W L : ℕ→ℕ} (μ : ∀ n : ℕ,Measure (BandMatrix (W n) (L n)))
    [∀ n,IsProbabilityMeasure (μ n)] (s : ℕ→ℝ) (z : ℕ→ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw))
    (hMean : ∀ R : ℝ,0≤R → ∃ C≥0,∀ᶠ n in atTop,∀ U : Set ℂ,
      MeasurableSet U → U⊆closedBall (0:ℂ) R →
      (∫ A,(scaledBandWindowCount (s n) (z n) U A:ℝ) ∂μ n)≤C*volume.real U)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBound : ∀ i,Bornology.IsBounded (B i)) :
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B).real S)
      (fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) atTop := by
  classical
  obtain ⟨R,hR,hRSub⟩ := (Bornology.isBounded_iUnion.mpr hBound).subset_ball_lt 0 (0:ℂ)
  have hSub (i : I) : B i⊆ball (0:ℂ) R := (subset_iUnion B i).trans hRSub
  obtain ⟨C,hC,hCMean⟩ := hMean R hR.le
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let η := ε/(4*(C+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨D,hD,hNull,hDSub,hSmall⟩ := exists_windowFamily_compactApproximation hB hSub hη
  let U := ⋃ i,B i∆D i
  have hDm (i : I) : MeasurableSet (D i) := (hD i).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i ↦ (hB i).symmDiff (hDm i)
  have hUSub : U⊆closedBall (0:ℂ) R := by
    apply iUnion_subset
    intro i
    exact symmDiff_subset_union.trans ((union_subset (hSub i) (hDSub i)).trans ball_subset_closedBall)
  have hUBound : Bornology.IsBounded U := (isCompact_closedBall (0:ℂ) R).isBounded.subset hUSub
  let P (n : ℕ) := scaledBandWindowCountVectorLaw (μ n) (s n) (z n) D
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw D
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw (μ n) (s n) (z n) hDm
  let : IsProbabilityMeasure Q := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hDm
  have hPQ (k : I→ℕ) : Tendsto (fun n ↦ (P n).real {k}) atTop (𝓝 (Q.real {k})) := by
    apply (ENNReal.tendsto_toReal (measure_ne_top Q {k})).comp
    have hLim := tendsto_scaledBandWindowCountProbabilities μ s z h hD hNull k
    simpa only [P,Q,scaledBandWindowCountVectorLaw_singleton _ _ _ hDm,
      PlanarPoissonSample.borelWindowCountVectorLaw_singleton_of_isCompact hD] using hLim
  have hVar := tendstoUniformly_discreteProbability_of_singletons P Q hPQ
  filter_upwards [hCMean,Metric.tendstoUniformly_iff.mp hVar (ε/2) (by positivity)] with n hn hV S
  let Rn := scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B
  let T := PlanarPoissonSample.borelWindowCountVectorLaw B
  have hIn (i : I) : B i∆D i⊆U := subset_iUnion (fun i ↦ B i∆D i) i
  have hA : |Rn.real S-(P n).real S|≤C*volume.real U :=
    (abs_scaledBandWindowCountVectorLaw_sub_le_mean (μ n) (s n) (z n) hB hDm hU hIn S).trans
      (hn U hU hUSub)
  have hB' : |T.real S-Q.real S|≤volume.real U :=
    PlanarPoissonSample.abs_borelWindowCountVectorLaw_sub_le_area hB hDm hU hUBound hIn S
  have hTotal : C*volume.real U+volume.real U<ε/4 := by
    rw [← add_one_mul]
    have he := mul_lt_mul_of_pos_left hSmall (by positivity : 0<C+1)
    change (C+1)*volume.real U<(C+1)*η at he
    convert he using 1
    unfold η
    field_simp
  have hMID : dist (Q.real S) ((P n).real S)<ε/2 := hV S
  change dist (T.real S) (Rn.real S)<ε
  calc
    dist (T.real S) (Rn.real S)≤dist (T.real S) (Q.real S)+
        (dist (Q.real S) ((P n).real S)+dist ((P n).real S) (Rn.real S)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _<ε := by
      rw [Real.dist_eq,dist_comm ((P n).real S),Real.dist_eq (Rn.real S)]
      linarith

/-- Uniform count-law convergence for all bounded Borel observation
windows, with their joint law taken from the unit Poisson process. -/
def BulkPoissonBorelWindowCountVariationLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ (r : ℕ) (B : Fin r→Set ℂ),
      (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      TendstoUniformlyOn (fun n (p : ℂ × Set (Fin r→ℕ)) ↦
        (scaledBandWindowCountVectorLaw (M (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B).real p.2)
        (fun p ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real p.2) atTop (bulk δ×ˢuniv)

/-- Uniform area domination of the expected unfolded counting measures. -/
def BulkUnfoldedWindowAreaBound
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ R : ℝ,0≤R → ∃ C≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,
      MeasurableSet U → U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
      (∫ A,(scaledBandWindowCount s z U A:ℝ) ∂M (W n) (L n))≤C*volume.real U

theorem bulkPoissonBorelWindowCountVariation_of_pointProcess
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ}
    (h : ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
      (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
        Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw))
    (hMean : BulkUnfoldedWindowAreaBound M ν) :
    BulkPoissonBorelWindowCountVariationLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale r B hB hBound
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_events_of_all_centers
    (A:=fun n w (S : Set (Fin r→ℕ)) ↦
      (scaledBandWindowCountVectorLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) w)) w B).real S)
    (u:=fun S ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real S) hK ?_
  intro z hz
  refine tendstoUniformly_borelWindowCountVectorLaw (fun n ↦ M (W n) (L n)) _ z
    (h δ hδ hδ' W L z hW hL hz hN hScale) ?_ hB hBound
  intro R hR
  obtain ⟨C,hC,he⟩ := hMean δ hδ hδ' W L hW hL hN hScale R hR
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with n hn
  exact hn (z n) (hz n)

end NHBandPoisson
