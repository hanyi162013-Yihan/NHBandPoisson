module

public import NHBandPoisson.PoissonMultiViewMatching
public import NHBandPoisson.SharedTargetCountVariation
public import NHBandPoisson.SingleCutWindowAgreement
public import NHBandPoisson.GrowingWindowFamilyPoissonRate
public import NHBandPoisson.BandWindowConfiguration

/-! The periodic matrix and its ordinary open cut can be matched
simultaneously to the same planar Poisson sample while retaining
their original coupling by deletion of the wraparound blocks. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

def cutPairView {W L : ℕ} (A : BandMatrix W L) (b : Bool) : BandMatrix W L :=
  match b with
  | false => A
  | true => cutPeriodicWrap A

theorem measurable_cutPairView (W L : ℕ) (b : Bool) :
    Measurable (fun A : BandMatrix W L ↦ cutPairView A b) := by
  cases b
  · exact measurable_id
  · exact (measurePreserving_cutPeriodicWrap W L).measurable

theorem abs_cutPair_jointCountLaw_sub_sharedTarget_le
    {W L : ℕ} (s : ℝ) (z : ℂ) {I : Type*} [Fintype I]
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (g : PlanarPoissonSample.State → I → ℕ)
    (hg : Measurable g) {ε : ℝ}
    (hVar : ∀ S : Set (I → ℕ),
      |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S -
        (PlanarPoissonSample.law.map g).real S| ≤ ε) (S : Set (Bool → I → ℕ)) :
    |((matrixLaw W L).map (fun A b i ↦ scaledBandWindowCount s z (B i) (cutPairView A b))).real S -
      (PlanarPoissonSample.law.map (fun q (_ : Bool) ↦ g q)).real S|≤
      cutPairWindowDisagreement W L s z B + ε := by
  let f (A : BandMatrix W L) (i : I) := scaledBandWindowCount s z (B i) A
  let F (A : BandMatrix W L) (b : Bool) := f (cutPairView A b)
  have hf : Measurable f := measurable_scaledBandWindowCountVector s z hB
  have hF : Measurable F := Measurable.of_eval fun b ↦ hf.comp (measurable_cutPairView W L b)
  have hEvents : {A | ∃ b,F A b≠f A} =
    {A | ∃ i, f A i≠f (cutPeriodicWrap A) i} := by
    ext A
    change (∃ b,F A b≠f A) ↔ ∃ i,f A i≠f (cutPeriodicWrap A) i
    constructor
    · rintro ⟨b,hb⟩
      cases b
      · exact (hb rfl).elim
      · by_contra hn
        apply hb
        funext i
        by_contra he
        exact hn ⟨i,Ne.symm he⟩
    · rintro ⟨i,hi⟩
      exact ⟨true,fun he ↦ hi (congrFun he i).symm⟩
  have h := abs_jointLaw_sub_sharedTarget_le (matrixLaw W L) PlanarPoissonSample.law
    hF hf hg (fun T _ ↦ hVar T) (MeasurableSet.of_discrete (s:=S))
  rw [hEvents] at h
  exact h

def BulkRingOpenPoissonJointMatching : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
          ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n,BandMatrix (W n) (L n))),
            P.map Prod.fst = PlanarPoissonSample.law.prod openUnitUniform ∧
              (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ b : Bool,
                let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
                let k := d n+1
                let U := ball (0:ℂ) (k:ℝ)
                MatchesWithin ((1/2:ℝ)^(d n))
                  (windowState U (fun i ↦ (s:ℂ)*(orderedEigenvalues (cutPairView (p.2 n) b) i-z n)))
                  (boundedWindowState k U p.1.1)

set_option maxHeartbeats 2300000 in
theorem bulkRingOpenPoissonJointMatching_of_borelCounts
    (hCounts : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkRingOpenPoissonJointMatching := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (b : Bool) :=
    fun i ↦ (s n:ℂ)*(orderedEigenvalues (cutPairView A b) i-z n)
  have hX (n : ℕ) (b : Bool) : Measurable (fun A ↦ X n A b) :=
    (measurable_unfoldedRingEigenvalues (s n) (z n)).comp (measurable_cutPairView _ _ b)
  obtain ⟨c,hc,hPos⟩ := hLower δ hδ hδ'
  have hW₀ (n : ℕ) := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) := (by decide : 0 < 4).trans_le (hL n)
  have hs (n : ℕ) : 0 < s n := by
    have hN₀ : 0 < ((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
    exact Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hPos _ (hW n) (z n) (hz n))))
  have hNull (n : ℕ) (b : Bool) (U : Set ℂ) (hU : MeasurableSet U) (hZero : volume U=0) :
      ∀ᵐ A ∂μ n, finitePointWindowCount (X n A b) U = 0 := by
    cases b
    · exact ae_scaledRingWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (z n) hU hZero
    · exact (measurePreserving_cutPeriodicWrap (W n) (L n)).quasiMeasurePreserving.ae
        (ae_scaledOpenWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (z n) hU hZero)
  refine exists_fullSequencePoissonMultiViewMatching_of_diskGridCounts μ X hX hNull ?_
  intro k m hm ε hε
  let B := diskGridCell k m
  have hB := measurableSet_diskGridCell k m
  have hBB (i : Fin (m*m)) : Bornology.IsBounded (B i) :=
    isBounded_ball.subset (diskGridCell_subset_ball k m i)
  have hRing := Metric.tendstoUniformlyOn_iff.mp
    (hCounts δ hδ hδ' W L hW hL hN hScale _ B hB hBB) (ε/2) (by positivity)
  have hCut := Metric.tendstoUniformlyOn_iff.mp
    (cutPair_unfoldedWindowDisagreement_tendstoUniformlyOn hδ hδ' hc hPos W L hW hL hN
      (singleCutBandwidthScale_of_poisson hN hScale) hB hBB) (ε/2) (by positivity)
  filter_upwards [hRing,hCut] with n hn hCutN
  intro S
  have hVar (T : Set (Fin (m*m) → ℕ)) :
      |(scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B).real T -
        (PlanarPoissonSample.law.map (PlanarPoissonSample.diskGridCount k m)).real T|≤ε/2 := by
    have h := hn (z n,T) ⟨hz n,mem_univ T⟩
    rw [dist_comm,Real.dist_eq] at h
    rw [PlanarPoissonSample.map_law_diskGridCount]
    exact h.le
  have hDis := hCutN (z n) (hz n)
  change dist (0:ℝ) (cutPairWindowDisagreement (W n) (L n) (s n) (z n) B)<ε/2 at hDis
  have hNonneg : 0 ≤ cutPairWindowDisagreement (W n) (L n) (s n) (z n) B := measureReal_nonneg
  rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg hNonneg] at hDis
  exact (abs_cutPair_jointCountLaw_sub_sharedTarget_le (s n) (z n) hB _
    (PlanarPoissonSample.measurable_diskGridCount _ _) hVar S).trans (by linarith only [hDis])

end NHBandPoisson
