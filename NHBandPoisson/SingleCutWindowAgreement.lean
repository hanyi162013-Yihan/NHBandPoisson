module

public import NHBandPoisson.SingleCutBorelWindowComparison
public import NHBandPoisson.ProductProbabilityVariation
public import NHBandPoisson.PoissonUniformWindowCountVariation

/-! With high probability, cutting the two corner blocks leaves all
counts in a finite family of bounded Borel windows unchanged. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

/-- Probability of a disagreement in at least one count, under the
coupling that deletes the two wraparound blocks. -/
noncomputable def cutPairWindowDisagreement {I : Type*} (W L : ℕ) (s : ℝ) (z : ℂ)
    (B : I→Set ℂ) : ℝ :=
  (matrixLaw W L).real {A | ∃ i,scaledBandWindowCount s z (B i) A≠
    scaledBandWindowCount s z (B i) (cutPeriodicWrap A)}

theorem tendsto_cutPairWindowDisagreement_zero {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (W L : ℕ→ℕ) (s : ℕ→ℝ) (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    (hs : ∀ n,0<s n) (hSN : ∀ n,c*((W n*L n:ℕ):ℝ)≤(s n)^2)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBb : ∀ i,Bornology.IsBounded (B i)) :
    Tendsto (fun n ↦ cutPairWindowDisagreement (W n) (L n) (s n) (z n) B) atTop (𝓝 0) := by
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (i : I) (A : BandMatrix (W n) (L n)) := scaledBandWindowCount (s n) (z n) (B i) A
  let Z (n : ℕ) (A : BandMatrix (W n) (L n)) := cutPeriodicWrap A
  let Y (n : ℕ) (i : I) (A : BandMatrix (W n) (L n)) := X n i (Z n A)
  let d (n : ℕ) (i : I) := ∫ A,|(X n i A:ℝ)-(Y n i A:ℝ)| ∂μ n
  have hD (i : I) : Tendsto (fun n ↦ d n i) atTop (𝓝 0) :=
    tendsto_integral_abs_cutPair_scaledWindowCount_sub_zero hδ hδ' hc W L s z hz hs hSN
      hW hL hN hScale (hB i) (hBb i)
  have hSum : Tendsto (fun n ↦ ∑ i,d n i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hD i)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  apply Eventually.of_forall
  intro n
  have hEvent : {A | ∃ i,X n i A≠Y n i A}=(⋃ i,{A | X n i A≠Y n i A}) := by
    ext A
    simp only [mem_ofPred_eq,mem_iUnion]
  change (μ n).real {A | ∃ i,X n i A≠Y n i A}≤_
  rw [hEvent]
  refine (measureReal_iUnion_fintype_le (μ:=μ n) (fun i ↦ {A | X n i A≠Y n i A})).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hX : Measurable (X n i) := measurable_scaledBandWindowCount (s n) (z n) (hB i)
  have hZ : MeasurePreserving (Z n) (μ n) (openMatrixLaw (W n) (L n)) :=
    measurePreserving_cutPeriodicWrap (W n) (L n)
  have hY : Measurable (Y n i) := hX.comp hZ.measurable
  have hInt (μ₀ : Measure (BandMatrix (W n) (L n))) [IsFiniteMeasure μ₀] :
      Integrable (fun A ↦ (X n i A:ℝ)) μ₀ := by
    let H (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
    have hH : Measurable H := measurable_unfoldedRingEigenvalues (s n) (z n)
    simp_rw [X,scaledBandWindowCount_cast_eq_sum]
    exact integrable_configurationWindowCount μ₀ hH (hB i)
  have hI : Integrable (fun A ↦ |(X n i A:ℝ)-(Y n i A:ℝ)|) (μ n) :=
    ((hInt _).sub (hZ.integrable_comp_of_integrable (hInt _))).abs
  exact measureReal_natDisagreement_le_integral_abs (μ n) hX hY hI

theorem cutPair_unfoldedWindowDisagreement_tendstoUniformlyOn
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) (hScale : SingleCutBandwidthScale W L)
    {I : Type*} [Fintype I] {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBb : ∀ i,Bornology.IsBounded (B i)) :
    TendstoUniformlyOn (fun n z ↦ cutPairWindowDisagreement (W n) (L n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)) z B) (fun _ ↦ 0) atTop (bulk δ) := by
  let A (n : ℕ) (z : ℂ) := cutPairWindowDisagreement (W n) (L n)
    (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)) z B
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  have he (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
      Tendsto (fun n ↦ A n (z n)) atTop (𝓝 0) := by
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
    have hN₀ (n : ℕ) : 0<((W n*L n:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n))
    have hν₀ (n : ℕ) : 0<ν (W n) (z n) := hc.trans_le (hν (W n) (hW n) (z n) (hz n))
    have hs (n : ℕ) : 0<s n := Real.sqrt_pos.mpr (mul_pos (hN₀ n) (hν₀ n))
    have hSN (n : ℕ) : c*((W n*L n:ℕ):ℝ)≤(s n)^2 := by
      unfold s
      rw [Real.sq_sqrt (mul_pos (hN₀ n) (hν₀ n)).le,mul_comm c]
      exact mul_le_mul_of_nonneg_left (hν (W n) (hW n) (z n) (hz n)) (hN₀ n).le
    exact tendsto_cutPairWindowDisagreement_zero hδ hδ' hc W L s z hz hs hSN hW hL hN hScale hB hBb
  have hU := tendstoUniformlyOn_events_of_all_centers (X:=Unit) (A:=fun n z _ ↦ A n z)
    (u:=fun _ ↦ 0) hK (fun z hz ↦ Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (he z hz) ε hε] with n hn u
      simpa only [dist_comm] using hn))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε] with n hn z hz
  exact hn (z,()) ⟨hz,mem_univ _⟩

/-- Under the original one-cut coupling, finitely many Borel counts
agree with probability tending to one, uniformly in the bulk center. -/
def BulkCutPairBorelWindowAgreement (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    SingleCutBandwidthScale W L →
    ∀ (r : ℕ) (B : Fin r→Set ℂ),
      (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      TendstoUniformlyOn (fun n z ↦ cutPairWindowDisagreement (W n) (L n)
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)) z B) (fun _ ↦ 0) atTop (bulk δ)

theorem bulkCutPairBorelWindowAgreement_of_bulkLower {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 → ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkCutPairBorelWindowAgreement ν := by
  intro δ hδ hδ' W L hW hL hN hScale r B hB hBb
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  exact cutPair_unfoldedWindowDisagreement_tendstoUniformlyOn hδ hδ' hc hν W L hW hL hN hScale hB hBb

end NHBandPoisson
