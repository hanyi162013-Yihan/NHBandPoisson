module

public import NHBandPoisson.PoissonFamilyAlmostSureMatching
public import NHBandPoisson.SeparatedPoissonGridCountVariation
public import NHBandPoisson.VagueConfigurationDilation

/-! The full sequence can be realized on one space with the original
matrix marginals and an independent planar Poisson sample at each
of countably many separating centers. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_eventual_finset_exhaustion (C : Type*) [Countable C] :
    ∃ E : ℕ → Finset C, ∀ c,∀ᶠ j in atTop,c∈E j := by
  classical
  let : Encodable C := Encodable.ofCountable C
  let E (j : ℕ) := (Finset.range j).biUnion (fun k ↦ (Encodable.decode (α:=C) k).toFinset)
  refine ⟨E,fun c ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (Encodable.encode c)] with j hj
  exact Finset.mem_biUnion.mpr ⟨Encodable.encode c,Finset.mem_range.mpr hj,by simp⟩

universe u

def BulkCountableSeparatedAlmostSureSpectra (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C],∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n c,‖a n c‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (c : C) := z n+a n c/(s n:ℂ)
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n,BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1)=independentPlanarPoissonSampleLaw C ∧
            (∀ n,P.map (fun p ↦ p.2 n)=μ (W n) (L n)) ∧
            ∀ᵐ p ∂P,
              Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ : C ↦ s n) (v n) (p.2 n)) atTop
                (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c))) ∧
              Tendsto (fun n ↦ jointScaledBandConfiguration
                (fun c ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n c))) (v n) (p.2 n)) atTop
                (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c)))

set_option maxHeartbeats 1900000 in
theorem bulkCountableSeparatedAlmostSureSpectra_of_counts
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} μ)
    (hNull : ∀ W L : ℕ,0<W → 0<L → ∀ s>0,∀ z : ℂ,∀ B : Set ℂ,
      MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ W L,scaledBandWindowCount s z B A=0)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkCountableSeparatedAlmostSureSpectra.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  obtain ⟨b,hb,hCν⟩ := hLower δ hδ hδ'
  have hν n : 0<bulkMeanDensityLimit (W n) (z n) := hb.trans_le (hCν (W n) (hW n) (z n) (hz n))
  have hW₀ n : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (hν n))
  obtain ⟨E,hE⟩ := exists_eventual_finset_exhaustion C
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (c : C) := fun j ↦
    (s n:ℂ)*(orderedEigenvalues A j-v n c)
  let ν := independentPlanarPoissonSampleLaw C
  have hX n c : Measurable (fun A ↦ X n A c) := measurable_unfoldedRingEigenvalues (s n) (v n c)
  have hXNull n (c : C) B (hB : MeasurableSet B) (hB₀ : volume B=0) :
      ∀ᵐ A ∂μ (W n) (L n),finitePointWindowCount (X n A c) B=0 :=
    hNull (W n) (L n) (hW₀ n) (hL₀ n) (s n) (hs n) (v n c) B hB hB₀
  obtain ⟨d,hd,P,hP,hMatrix,hMatch⟩ := exists_fullSequencePoissonFamilyMatching_of_diskGridCounts
    (fun n ↦ μ (W n) (L n)) ν map_independentPlanarPoissonSampleLaw_eval E X hX hXNull
    (fun j k m _ ε hε ↦ eventually_recenteredBand_diskGridCounts_variation hCount hδ hδ'
      W L hW hL hN hScale a R hR hA hGrowth hSep z hz hν (E j) k m hε)
  refine ⟨P,?_,hMatrix,?_⟩
  · change P.map (Prod.fst ∘ Prod.fst)=_
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  have hk : Tendsto (fun n ↦ d n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (d n)) hd
  have hr : Tendsto (fun n ↦ (1/2:ℝ)^(d n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  let r (n : ℕ) (c : C) := Real.sqrt (bulkMeanDensityLimit (W n) (v n c)/bulkMeanDensityLimit (W n) (z n))
  have hFactors (c : C) := tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
    (fun n ↦ 2*R n+1) (fun n ↦ by linarith only [hR n]) hGrowth z (fun n ↦ a n c) hz
    (fun n ↦ by linarith only [hR n,hA n c])
  filter_upwards [hMatch] with p hp
  have hVague (c : C) : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (X n (p.2 n) c))
      atTop (𝓝 (PlanarPoissonSample.configuration (p.1.1 c))) := by
    apply tendsto_configuration_of_matchesWithin_expandingBalls _ _ _ hk hr
    filter_upwards [hp,hd.eventually (hE c)] with n hn hc
    exact hn ⟨c,hc⟩
  refine ⟨tendsto_pi_nhds.mpr hVague,tendsto_pi_nhds.mpr fun c ↦ ?_⟩
  have hFactor : Tendsto (fun n ↦ r n c) atTop (𝓝 1) := (hFactors c).1
  have h := PlanarVagueMeasure.tendsto_ofFinite_dilation_of_tendsto (fun n ↦ X n (p.2 n) c) (hVague c) hFactor
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change PlanarVagueMeasure.ofFinite (fun j ↦ (r n c:ℂ)*X n (p.2 n) c j) =
    PlanarVagueMeasure.ofFinite (fun j ↦
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n c)):ℂ)*(orderedEigenvalues (p.2 n) j-v n c))
  have hEq : r n c*s n=Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n c)) := (hFactors c).2 n
  congr 1
  funext j
  unfold X
  rw [← mul_assoc,← Complex.ofReal_mul,hEq]

end NHBandPoisson
