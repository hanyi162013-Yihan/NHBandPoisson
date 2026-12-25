module

public import NHBandPoisson.CountableSeparatedRingOpenSpectralMatching

/-! The periodic matrix and its ordinary cut can be realized jointly
so that at each separating center both spectra converge almost surely
to the same independent Poisson sample for that center. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

universe u

def BulkCountableSeparatedRingOpenAlmostSureSpectra : Prop :=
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
            (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
            (∀ n,P.map (fun p ↦ cutPeriodicWrap (p.2 n))=openMatrixLaw (W n) (L n)) ∧
            (∀ n,P.map (fun p ↦ (p.2 n,cutPeriodicWrap (p.2 n)))=
              (matrixLaw (W n) (L n)).map (fun A ↦ (A,cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P,∀ b : Bool,
              Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ : C ↦ s n) (v n)
                (cutPairView (p.2 n) b)) atTop (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c))) ∧
              Tendsto (fun n ↦ jointScaledBandConfiguration
                (fun c ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n c))) (v n)
                (cutPairView (p.2 n) b)) atTop (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c)))

set_option maxHeartbeats 2500000 in
theorem bulkCountableSeparatedRingOpenAlmostSureSpectra_of_counts
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkCountableSeparatedRingOpenAlmostSureSpectra.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  obtain ⟨E,hE,d,hd,P,hP,hMatrix,hMatch⟩ :=
    bulkCountableSeparatedRingOpenSpectralMatching_of_counts hCount hLower
      δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (d : C×Bool) := fun j ↦
    (s n:ℂ)*(orderedEigenvalues (cutPairView A d.2) j-v n d.1)
  have hCut n := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hEval n : Measurable (fun p : ((C → PlanarPoissonSample.State) × ℝ) × (∀ n,BandMatrix (W n) (L n)) ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  refine ⟨P,?_,hMatrix,fun n ↦ ?_,fun n ↦ ?_,?_⟩
  · change P.map (Prod.fst ∘ Prod.fst)=_
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  · calc
      _ = (P.map (fun p ↦ p.2 n)).map cutPeriodicWrap := (Measure.map_map (hCut n).measurable (hEval n)).symm
      _ = _ := (congrArg (Measure.map cutPeriodicWrap) (hMatrix n)).trans (hCut n).map_eq
  · let F (A : BandMatrix (W n) (L n)) := (A,cutPeriodicWrap A)
    have hF : Measurable F := measurable_id.prodMk (hCut n).measurable
    calc
      _ = (P.map (fun p ↦ p.2 n)).map F := (Measure.map_map hF (hEval n)).symm
      _ = _ := congrArg (Measure.map F) (hMatrix n)
  have hk : Tendsto (fun n ↦ d n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (d n)) hd
  have hr : Tendsto (fun n ↦ (1/2:ℝ)^(d n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  let r (n : ℕ) (i : C) := Real.sqrt (bulkMeanDensityLimit (W n) (v n i)/bulkMeanDensityLimit (W n) (z n))
  have hFactors (i : C) := tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
    (fun n ↦ 2*R n+1) (fun n ↦ by linarith only [hR n]) hGrowth z (fun n ↦ a n i) hz
    (fun n ↦ by linarith only [hR n,hA n i])
  filter_upwards [hMatch] with p hp b
  have hVague (i : C) : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (X n (p.2 n) (i,b)))
      atTop (𝓝 (PlanarPoissonSample.configuration (p.1.1 i))) := by
    apply tendsto_configuration_of_matchesWithin_expandingBalls _ _ _ hk hr
    filter_upwards [hp,hd.eventually (hE i)] with n hn hi
    exact hn ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩⟩
  refine ⟨tendsto_pi_nhds.mpr hVague,tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hFactor : Tendsto (fun n ↦ r n i) atTop (𝓝 1) := (hFactors i).1
  have h := PlanarVagueMeasure.tendsto_ofFinite_dilation_of_tendsto (fun n ↦ X n (p.2 n) (i,b)) (hVague i) hFactor
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change PlanarVagueMeasure.ofFinite (fun j ↦ (r n i:ℂ)*X n (p.2 n) (i,b) j) =
    PlanarVagueMeasure.ofFinite (fun j ↦ (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i)):ℂ)*
      (orderedEigenvalues (cutPairView (p.2 n) b) j-v n i))
  have hEq : r n i*s n=Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n i)) := (hFactors i).2 n
  congr 1
  funext j
  unfold X
  rw [← mul_assoc,← Complex.ofReal_mul,hEq]

end NHBandPoisson
