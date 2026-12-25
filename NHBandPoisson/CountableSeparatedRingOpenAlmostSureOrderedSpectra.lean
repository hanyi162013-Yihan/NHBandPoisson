module

public import NHBandPoisson.CountableSeparatedRingOpenSpectralMatching
public import NHBandPoisson.RingOpenOrderedSpectralCoupling
public import NHBandPoisson.RankedBandUnfoldingDilation

/-! At countably many separating centers the radially ordered periodic
and open spectra converge almost surely to independent ordered Poisson
samples, using the original wraparound deletion coupling. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

universe u

def BulkCountableSeparatedRingOpenAlmostSureOrderedSpectra : Prop :=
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
            ∀ᵐ p ∂P, ∀ b : Bool,
              Tendsto (fun n c ↦ rankedUnfoldedBandSpectrum (s n) (v n c) (cutPairView (p.2 n) b))
                atTop (𝓝 (fun c ↦ PlanarPoissonSample.radialSpectralPoint (p.1.1 c))) ∧
              Tendsto (fun n c ↦ rankedUnfoldedBandSpectrum
                (Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)))
                (v n c) (cutPairView (p.2 n) b))
                atTop (𝓝 (fun c ↦ PlanarPoissonSample.radialSpectralPoint (p.1.1 c)))

set_option maxHeartbeats 8500000 in
theorem bulkCountableSeparatedRingOpenAlmostSureOrderedSpectra_of_matching
    (hMatchAll : BulkCountableSeparatedRingOpenSpectralMatching.{u})
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkCountableSeparatedRingOpenAlmostSureOrderedSpectra.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  obtain ⟨E,hE,d,hd,P,hP,hMatrix,hMatch⟩ :=
    hMatchAll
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
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P (independentPlanarPoissonSampleLaw C) := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hState (c : C) : MeasurePreserving (fun p : S ↦ O p c) P PlanarPoissonSample.law :=
    (⟨measurable_pi_apply c, map_independentPlanarPoissonSampleLaw_eval c⟩ :
      MeasurePreserving (fun x : C → PlanarPoissonSample.State ↦ x c)
        (independentPlanarPoissonSampleLaw C) PlanarPoissonSample.law).comp hO
  have hGood : ∀ᵐ p ∂P, ∀ c : C,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (O p c) q‖) ∧
      PlanarPoissonSample.atoms (O p c) = Measure.sum
        (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (O p c) q)) := by
    apply ae_all_iff.mpr
    intro c
    exact (hState c).quasiMeasurePreserving.ae
      ((PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono fun _ h ↦ h.1).and
        PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  filter_upwards [hMatch, hGood] with p hp hGoodP b
  have hRank (i : C) : Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (v n i) (cutPairView (p.2 n) b))
      atTop (𝓝 (PlanarPoissonSample.radialSpectralPoint (O p i))) := by
    apply PlanarPoissonSample.tendsto_finiteRankedReadout_of_matchesWithin_expandingBalls
      (fun n ↦ X n (p.2 n) (i,b)) (O p i) (hGoodP i).1 (hGoodP i).2 (fun n ↦ d n + 1) hk
      (fun n ↦ (1 / 2 : ℝ) ^ d n) hr
    filter_upwards [hp, hd.eventually (hE i)] with n hn hi
    exact hn ⟨(i,b), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩⟩
  refine ⟨tendsto_pi_nhds.mpr hRank, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  exact tendsto_rankedUnfoldedBandSpectrum_of_scaleFactor (fun n ↦ cutPairView (p.2 n) b)
    (fun n ↦ v n i) s (fun n ↦ r n i) _ (hFactors i).1 (hFactors i).2 (hRank i)

end NHBandPoisson
