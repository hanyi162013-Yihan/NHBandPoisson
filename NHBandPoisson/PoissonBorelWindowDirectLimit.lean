module

public import NHBandPoisson.PoissonDisjointWindowDirectLimit
public import NHBandPoisson.PlanarPoissonBorelWindowCounts
public import NHBandPoisson.SingleCutWindowTotalVariation

/-! The direct count proof also gives the joint laws for overlapping
windows by summing the counts of the membership regions. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

theorem scaledBandWindowCountVectorLaw_eq_membership_map {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    scaledBandWindowCountVectorLaw μ s z B=
      (scaledBandWindowCountVectorLaw μ s z (fun J : WindowMembershipPatterns I ↦
        windowMembershipRegion B J.val)).map windowCountsOfMembershipCounts := by
  let C (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  let F (A : BandMatrix W L) (i : I) := scaledBandWindowCount s z (B i) A
  let G (A : BandMatrix W L) (J : WindowMembershipPatterns I) := scaledBandWindowCount s z (C J) A
  let T := windowCountsOfMembershipCounts (I:=I)
  have hC (J : WindowMembershipPatterns I) : MeasurableSet (C J) := measurableSet_windowMembershipRegion hB _
  have hG : Measurable G := measurable_scaledBandWindowCountVector s z hC
  have hT : Measurable T := Measurable.of_discrete
  change μ.map F=(μ.map G).map T
  rw [Measure.map_map hT hG]
  congr 1
  funext A i
  let X := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let m := (PlanarVagueMeasure.ofFinite X).measure
  have he {U : Set ℂ} (hU : MeasurableSet U) :
      m U=(scaledBandWindowCount s z U A:ℝ≥0∞) := measure_ofFinite_eq_windowCount X hU
  have h := windowCountsOfMembershipCounts_natCast_eq_measure m hB (G A) (fun J ↦ he (hC J)) i
  rw [he (hB i)] at h
  exact_mod_cast h.symm

theorem tendstoUniformly_borelWindowCountVectorLaw_direct_of_bulkLower
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,0<W→∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {I : Type*} [Fintype I] (B : I→Set ℂ)
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    TendstoUniformly (fun n S ↦ (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
      (s n) (z n) B).real S) (fun S ↦ (borelWindowCountVectorLaw B).real S) atTop := by
  intro s
  let C (J : WindowMembershipPatterns I) := windowMembershipRegion B J.val
  let T := windowCountsOfMembershipCounts (I:=I)
  have hC (J : WindowMembershipPatterns I) : MeasurableSet (C J) := measurableSet_windowMembershipRegion hB _
  have hCb (J : WindowMembershipPatterns I) : Bornology.IsBounded (C J) := isBounded_windowMembershipRegion hBb J
  have hT : Measurable T := Measurable.of_discrete
  have h := tendstoUniformly_disjointWindowCountVectorLaw_of_bulkLower hδ hδ' hc hLower
    W L z hz hW hL hN hScale C hC hCb (pairwise_disjoint_windowMembershipRegion B)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn S
  have hS : MeasurableSet S := S.to_countable.measurableSet
  change dist ((borelWindowCountVectorLaw B).real S)
    ((scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B).real S)<ε
  rw [borelWindowCountVectorLaw_eq_membershipProduct hB hBb,
    scaledBandWindowCountVectorLaw_eq_membership_map _ _ _ hB]
  change dist (((planarPoissonWindowCountVectorLaw C).map T).real S)
    (((scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) C).map T).real S)<ε
  rw [measureReal_def,measureReal_def,Measure.map_apply hT hS,Measure.map_apply hT hS]
  exact hn (T ⁻¹' S)

theorem bulkPoissonBorelWindowCountVariation_direct_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale k B hB hBb
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_events_of_all_centers
    (A:=fun n w (S : Set (Fin k→ℕ)) ↦
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) w)) w B).real S)
    (u:=fun S ↦ (borelWindowCountVectorLaw B).real S) hK ?_
  intro z hz
  exact tendstoUniformly_borelWindowCountVectorLaw_direct_of_bulkLower hδ hδ' hc
    (fun w hw ↦ hν w (Nat.succ_le_iff.mpr hw)) W L z hz hW hL hN hScale B hB hBb

theorem openBulkPoissonBorelWindowCountVariation_direct_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPoissonBorelWindowCountVariationLimit openMatrixLaw bulkMeanDensityLimit := by
  intro δ hδ hδ' W L hW hL hN hScale k B hB hBb
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hRing := bulkPoissonBorelWindowCountVariation_direct_of_bulkLower hLower
    δ hδ hδ' W L hW hL hN hScale k B hB hBb
  have hCut := cutPair_unfoldedWindowCountVariation_tendstoUniformlyOn hδ hδ' hc hν W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale) hB hBb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hRing (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hCut (ε/2) (by positivity)] with n hn ho p hp
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) p.1)
  let P := (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s p.1 B).real p.2
  let O := (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s p.1 B).real p.2
  let Q := (borelWindowCountVectorLaw B).real p.2
  have he := ho p hp
  change dist (0:ℝ) |P-O|<ε/2 at he
  rw [Real.dist_eq,zero_sub,abs_neg,abs_abs,← Real.dist_eq] at he
  change dist Q O<ε
  exact (dist_triangle Q P O).trans_lt (by linarith [hn p hp,he])

end NHBandPoisson
