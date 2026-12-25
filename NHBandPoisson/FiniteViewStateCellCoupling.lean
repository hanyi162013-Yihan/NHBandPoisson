module

public import NHBandPoisson.FullSequenceLabelCoupling
public import NHBandPoisson.WindowStateCellCoverage

/-! Matching finite configurations in count cells along one coupling
of the full sequence, with possibly different observations at each
resolution. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson (State configuration MatchesWithin)
open PlanarVagueMeasure (borelWindowCountVector)

set_option maxHeartbeats 1600000 in
theorem exists_fullSequenceStateViewsMatching_of_cellCounts
    {Ω J : ℕ → Type*} {C : Type*} [Fintype C] [∀ j,Fintype (J j)]
    [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (p : ∀ j n,Ω n → C → State) (q : ℕ → Y → C → State)
    (hp : ∀ j n c,Measurable (fun a ↦ p j n a c)) (hq : ∀ j c,Measurable (fun y ↦ q j y c))
    (B : ∀ j,J j → Set ℂ) (hB : ∀ j i,MeasurableSet (B j i))
    (hBb : ∀ j i,Bornology.IsBounded (B j i))
    (hDis : ∀ j,Pairwise fun i l ↦ Disjoint (B j i) (B j l))
    (r : ℕ → ℝ) (hDiam : ∀ j i x y,x∈B j i → y∈B j i → ‖x-y‖≤r j)
    (hSource : ∀ j n c,∀ᵐ a ∂μ n,∀ i ∈ Finset.range (p j n a c).1,∃ l,(p j n a c).2 i∈B j l)
    (hTarget : ∀ j c,∀ᵐ y ∂ν,∀ i ∈ Finset.range (q j y c).1,∃ l,(q j y c).2 i∈B j l)
    (hVar : ∀ j,∀ ε>0,∀ᶠ n in atTop,∀ S : Set (C → J j → ℕ),
      |((μ n).map (fun a c ↦ borelWindowCountVector (B j) (configuration (p j n a c)))).real S -
        (ν.map (fun y c ↦ borelWindowCountVector (B j) (configuration (q j y c)))).real S|≤ε) :
    ∃ d : ℕ → ℕ,Tendsto d atTop atTop ∧
      ∃ P : Measure ((Y × ℝ) × (∀ n,Ω n)),
        P.map (fun a ↦ a.1.1)=ν ∧
          (∀ n,P.map (fun a ↦ a.2 n)=μ n) ∧
          ∀ᵐ a ∂P,∀ᶠ n in atTop,∀ c,MatchesWithin (r (d n)) (p (d n) n (a.2 n) c) (q (d n) a.1.1 c) := by
  let f (j n : ℕ) (a : Ω n) (c : C) := borelWindowCountVector (B j) (configuration (p j n a c))
  let g (j : ℕ) (y : Y) (c : C) := borelWindowCountVector (B j) (configuration (q j y c))
  have hm (j : ℕ) := (PlanarVagueMeasure.measurable_borelWindowCountVector (hB j) (hBb j)).comp
    FinitePlanarPoisson.continuous_configuration.measurable
  have hf (j n : ℕ) : Measurable (f j n) := Measurable.of_eval fun c ↦ (hm j).comp (hp j n c)
  have hg (j : ℕ) : Measurable (g j) := Measurable.of_eval fun c ↦ (hm j).comp (hq j c)
  obtain ⟨d,hd,P,hP,hMarg,hEq⟩ := exists_fullSequenceCommonUniformLabelCoupling μ ν f g hf hg hVar
  have hPt : P.map (fun a ↦ a.1.1)=ν := by
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨d,hd,P,hPt,hMarg,?_⟩
  have hSrc : ∀ᵐ a ∂P,∀ n c,∀ i∈Finset.range (p (d n) n (a.2 n) c).1,
      ∃ l,(p (d n) n (a.2 n) c).2 i∈B (d n) l := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro c
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable
      ((hMarg n).symm ▸ hSource (d n) n c)
  have hProjection : Measurable (fun a : (Y × ℝ) × (∀ n,Ω n) ↦ a.1.1) :=
    measurable_fst.comp measurable_fst
  have hTargetLaw : ∀ᵐ y ∂ν,∀ j c,∀ i∈Finset.range (q j y c).1,∃ l,(q j y c).2 i∈B j l :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hTarget j)
  have hTar := ae_of_ae_map hProjection.aemeasurable (hPt.symm ▸ hTargetLaw)
  filter_upwards [hEq,hSrc,hTar] with a ha hS hQ
  filter_upwards [ha] with n hn c
  exact matchesWithin_of_equal_borelWindowCountVectors _ _ (hB (d n)) (hDis (d n))
    (hS n c) (hQ (d n) c) (congrFun hn c) (hDiam (d n))

end NHBandPoisson
