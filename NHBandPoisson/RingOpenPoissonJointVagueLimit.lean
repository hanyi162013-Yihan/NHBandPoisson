module

public import NHBandPoisson.RingOpenPoissonJointMatching
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! The usual one-cut coupling of the periodic and open spectra can
be realized across all sizes so that both limits are the same
unit planar Poisson process almost surely. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

def BulkRingOpenPoissonJointVagueLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
        ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n,BandMatrix (W n) (L n))),
          P.map (fun p ↦ p.1.1) = PlanarPoissonSample.law ∧
            (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ cutPeriodicWrap (p.2 n)) = openMatrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ (p.2 n,cutPeriodicWrap (p.2 n))) =
              (matrixLaw (W n) (L n)).map (fun A ↦ (A,cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P, ∀ b : Bool,
              Tendsto (fun n ↦
                let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
                PlanarVagueMeasure.ofFinite
                  (fun i ↦ (s:ℂ)*(orderedEigenvalues (cutPairView (p.2 n) b) i-z n)))
                atTop (𝓝 (PlanarPoissonSample.configuration p.1.1))

theorem bulkRingOpenPoissonJointVagueLimit_of_matching (hMatch : BulkRingOpenPoissonJointMatching) :
    BulkRingOpenPoissonJointVagueLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨d,hd,P,hP,hMarg,hEv⟩ := hMatch δ hδ hδ' W L hW hL hN hScale z hz
  have hCut (n : ℕ) := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hEval (n : ℕ) :
      Measurable (fun p : (PlanarPoissonSample.State × ℝ) × (∀ i,BandMatrix (W i) (L i)) ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  refine ⟨P,?_,hMarg,fun n ↦ ?_,fun n ↦ ?_,?_⟩
  · change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  · calc
      _ = (P.map (fun p ↦ p.2 n)).map cutPeriodicWrap := (Measure.map_map (hCut n).measurable (hEval n)).symm
      _ = _ := (congrArg (Measure.map cutPeriodicWrap) (hMarg n)).trans (hCut n).map_eq
  · let F (A : BandMatrix (W n) (L n)) := (A,cutPeriodicWrap A)
    have hF : Measurable F := measurable_id.prodMk (hCut n).measurable
    calc
      _ = (P.map (fun p ↦ p.2 n)).map F := (Measure.map_map hF (hEval n)).symm
      _ = _ := congrArg (Measure.map F) (hMarg n)
  have hk : Tendsto (fun n ↦ d n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (d n)) hd
  have hr : Tendsto (fun n ↦ (1/2:ℝ)^(d n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  filter_upwards [hEv] with p hp
  intro b
  exact tendsto_configuration_of_matchesWithin_expandingBalls _ p.1.1 _ hk hr
    (hp.mono fun n hn ↦ hn b)

end NHBandPoisson
