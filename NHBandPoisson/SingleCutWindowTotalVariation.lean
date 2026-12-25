module

public import NHBandPoisson.SingleCutWindowAgreement
public import NHBandPoisson.ProductProbabilityVariation

/-! The ring and ordinary path count laws are close in total variation
at the bandwidth for one cut, even before taking a Poisson limit. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

theorem abs_cutPair_scaledWindowCountVectorLaw_sub_le_disagreement {W L : ℕ}
    (s : ℝ) (z : ℂ) {I : Type*} [Fintype I] {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (S : Set (I→ℕ)) :
    |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
      (scaledBandWindowCountVectorLaw (openMatrixLaw W L) s z B).real S|≤
        cutPairWindowDisagreement W L s z B := by
  let μ := matrixLaw W L
  let F (A : BandMatrix W L) := fun i ↦ scaledBandWindowCount s z (B i) A
  let Z := cutPeriodicWrap (W:=W) (ℓ:=L)
  let G := F ∘ Z
  have hF : Measurable F := measurable_scaledBandWindowCountVector s z hB
  have hZ : MeasurePreserving Z μ (openMatrixLaw W L) := measurePreserving_cutPeriodicWrap W L
  have hG : Measurable G := hF.comp hZ.measurable
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hQ : (openMatrixLaw W L).map F=μ.map G := by
    rw [← hZ.map_eq,Measure.map_map hF hZ.measurable]
  change |(μ.map F).real S-((openMatrixLaw W L).map F).real S|≤_
  rw [hQ]
  apply abs_measureReal_map_sub_le_of_agree_outside μ hF hG hS
  intro A hA
  change ¬∃ i,F A i≠G A i at hA
  funext i
  by_contra h
  exact hA ⟨i,h⟩

theorem cutPair_unfoldedWindowCountVariation_tendstoUniformlyOn
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBb : ∀ i,Bornology.IsBounded (B i)) :
    TendstoUniformlyOn (fun n (p : ℂ×Set (I→ℕ)) ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)
      |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s p.1 B).real p.2-
        (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s p.1 B).real p.2|)
      (fun _ ↦ 0) atTop (bulk δ×ˢuniv) := by
  have h := cutPair_unfoldedWindowDisagreement_tendstoUniformlyOn
    hδ hδ' hc hν W L hW hL hN hScale hB hBb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn p hp
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)
  have hNear := hn p.1 hp.1
  change dist (0:ℝ) (cutPairWindowDisagreement (W n) (L n) s p.1 B)<ε at hNear
  have hn₀ : 0≤cutPairWindowDisagreement (W n) (L n) s p.1 B := measureReal_nonneg
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hn₀] at hNear
  dsimp only
  rw [Real.dist_eq,zero_sub,abs_neg,abs_abs]
  exact (abs_cutPair_scaledWindowCountVectorLaw_sub_le_disagreement s p.1 hB p.2).trans_lt hNear

end NHBandPoisson
