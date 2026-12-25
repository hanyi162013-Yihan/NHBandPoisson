module

public import NHBandPoisson.FiniteWindowPoissonMatching
public import NHBandPoisson.BandWindowConfiguration
public import NHBandPoisson.GridInsideBorelWindow

/-! Apply the configuration matching coupling to unfolded matrix
eigenvalues in a Borel window using a square grid. -/

@[expose] public section

open MeasureTheory Metric Set Filter

namespace NHBandPoisson

theorem exists_gridWindowPoissonMatchingCoupling_of_counts {W L : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m)
    (cells : I ≃ Fin m × Fin m) {U : Set ℂ} (hU : MeasurableSet U) (hUR : U ⊆ planarRectangle (-R) R (-R) R)
    (hUb : Bornology.IsBounded U)
    (ν : Measure Ω) [IsProbabilityMeasure ν] {q : Ω → FinitePlanarPoisson.State} (hq : Measurable q)
    (hTarget : ν.map (FinitePlanarPoisson.configuration ∘ q) =
      (FinitePlanarPoisson.windowLaw U hUb : Measure PlanarVagueMeasure))
    (hNull : ∀ B : Set ℂ, MeasurableSet B → volume B = 0 →
      ∀ᵐ A ∂μ, scaledBandWindowCount s z B A = 0)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(scaledBandWindowCountVectorLaw μ s z (fun i ↦ U ∩ planarGridCell R m (cells i))).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw (fun i ↦ U ∩ planarGridCell R m (cells i))).real S| ≤ ε) :
    ∃ γ : Measure (BandMatrix W L × Ω), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      1 - ε ≤ γ.real {p | FinitePlanarPoisson.MatchesWithin (4*R/(m:ℝ))
        (FinitePlanarPoisson.windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues p.1 j-z))) (q p.2)} := by
  let B (i : I) := U ∩ planarGridCell R m (cells i)
  let Q := ⋃ i,B i
  have hB i : MeasurableSet (B i) := hU.inter (measurableSet_planarGridCell R m (cells i))
  have hDis : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun _ _ hij ↦
    (pairwise_disjoint_planarGridCell hR m (cells.injective.ne hij)).mono inter_subset_right inter_subset_right
  have hCover : Q =ᵐ[(volume : Measure ℂ)] U := by
    have he : Q = ⋃ k, U ∩ planarGridCell R m k :=
      cells.surjective.iUnion_comp (fun k ↦ U ∩ planarGridCell R m k)
    rw [he]
    exact iUnion_inter_planarGridCell_ae_eq hR hm hUR
  have hAvoid : ∀ᵐ A ∂μ, scaledBandWindowCount s z (U \ Q) A = 0 :=
    hNull _ (hU.diff (MeasurableSet.iUnion hB)) (ae_eq_set.mp hCover).2
  refine exists_windowPoissonMatchingCoupling_of_counts μ (measurable_unfoldedRingEigenvalues s z) hU hUb
    ν hq hTarget hB (fun _ ↦ inter_subset_left) hDis hCover hAvoid ?_ hVar
  intro i x y hx hy
  let c := planarGridCenter R m (cells i)
  calc
    ‖x-y‖ = ‖(x-c)-(y-c)‖ := by congr 1; ring
    _ ≤ ‖x-c‖+‖y-c‖ := norm_sub_le _ _
    _ ≤ 2*R/(m:ℝ)+2*R/(m:ℝ) :=
      add_le_add (norm_sub_planarGridCenter_le hx.2) (norm_sub_planarGridCenter_le hy.2)
    _ = 4*R/(m:ℝ) := by ring

theorem gridWindowPoissonMatching_of_counts {W L : ℕ} {I : Type*} [Fintype I] (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m)
    (cells : I ≃ Fin m × Fin m) {U : Set ℂ} (hU : MeasurableSet U) (hUR : U ⊆ planarRectangle (-R) R (-R) R)
    (hNull : ∀ B : Set ℂ, MeasurableSet B → volume B = 0 →
      ∀ᵐ A ∂μ, scaledBandWindowCount s z B A = 0)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(scaledBandWindowCountVectorLaw μ s z (fun i ↦ U ∩ planarGridCell R m (cells i))).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw (fun i ↦ U ∩ planarGridCell R m (cells i))).real S| ≤ ε) :
    FiniteWindowPoissonMatching μ (fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) U (4*R/(m:ℝ)) ε := by
  let ρ := (volume : Measure ℂ).restrict U
  have hUb : Bornology.IsBounded U :=
    (isCompact_closedBall (0:ℂ) (2*R)).isBounded.subset (hUR.trans planarSquare_subset_closedBall)
  have : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = volume.restrict U from rfl,Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hUb⟩
  exact exists_gridWindowPoissonMatchingCoupling_of_counts μ s z hR hm cells hU hUR hUb
    (FinitePlanarPoisson.stateLaw ρ) measurable_id rfl hNull hVar

end NHBandPoisson
