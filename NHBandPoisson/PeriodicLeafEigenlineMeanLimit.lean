module

public import NHBandPoisson.PeriodicPartitionWindowMassLimit
public import NHBandPoisson.PeriodicLeafEigenlineReadout
public import NHBandPoisson.PoissonWindowRareEventMass

/-! Right eigenlines counted at their high-mass path pieces have
limiting expected counts at the corresponding site fractions. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology Matrix BigOperators

namespace NHBandPoisson

variable {W L : ℕ}

theorem integrable_periodicRightLeafWindowCount (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    (P : OpenPathPartition L) (i : P.Leaf) {U : Set ℂ} (hU : MeasurableSet U) (ε : ℝ) :
    Integrable (periodicRightLeafWindowCount P i U ε) μ := by
  apply (integrable_eigenvalueCountIn_real μ hU).mono'
    (measurable_periodicRightLeafWindowCount P i hU ε).aestronglyMeasurable
  apply ae_of_all
  intro A
  have h := periodicRightLeafWindowCount_nonneg_le P i U ε A
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem abs_integral_periodicRightLeafWindowCount_sub_mass_le
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    (P : OpenPathPartition L) (i : P.Leaf) {U : Set ℂ} (hU : MeasurableSet U) {ε : ℝ} (hε : 0≤ε) :
    |(∫ A,periodicRightLeafWindowCount P i U ε A ∂μ)-
        (∫ A,rightEigenlineWindowBlockSetMass U (P.leafBlocks i) A ∂μ)|≤
      ε*(∫ A,(eigenvalueCountIn A U:ℝ) ∂μ)+
        (∫ A in periodicRightLeafWindowReadoutFailure P U ε,(eigenvalueCountIn A U:ℝ) ∂μ) := by
  classical
  let F (A : BandMatrix W L) := periodicRightLeafWindowCount P i U ε A
  let H (A : BandMatrix W L) := rightEigenlineWindowBlockSetMass U (P.leafBlocks i) A
  let E := periodicRightLeafWindowReadoutFailure (W:=W) P U ε
  let K (A : BandMatrix W L) := (eigenvalueCountIn A U:ℝ)
  have hE : MeasurableSet E := measurableSet_periodicRightLeafWindowReadoutFailure P hU ε
  have hF : Integrable F μ := integrable_periodicRightLeafWindowCount μ P i hU ε
  have hH : Integrable H μ := integrable_rightEigenlineWindowBlockSetMass μ hU (P.leafBlocks i)
  have hK : Integrable K μ := integrable_eigenvalueCountIn_real μ hU
  have hC : Integrable (fun A ↦ ε*K A+E.indicator K A) μ := (hK.const_mul _).add (hK.indicator hE)
  have hNorm : ∀ᵐ A ∂μ,‖F A-H A‖≤ε*K A+E.indicator K A := by
    apply ae_of_all
    intro A
    have h := abs_periodicRightLeafWindowCount_sub_mass_le P i U hε A
    change |F A-H A|≤(if A∈E then 1 else ε)*K A at h
    rw [Real.norm_eq_abs]
    by_cases hA : A∈E
    · rw [ite_eq_left hA,one_mul] at h
      rw [indicator_of_mem hA]
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hε (Nat.cast_nonneg _)))
    · rw [ite_eq_right hA] at h
      rw [indicator_of_notMem hA,add_zero]
      exact h
  change |(∫ A,F A ∂μ)-(∫ A,H A ∂μ)|≤ε*(∫ A,K A ∂μ)+(∫ A in E,K A ∂μ)
  rw [← integral_sub hF hH,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hC hNorm).trans_eq ?_
  rw [integral_add (hK.const_mul _) (hK.indicator hE),integral_const_mul,integral_indicator hE]

universe u

def BulkPeriodicRightLeafWindowMeanLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf)
        (p : I → ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ i : I,
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
              periodicRightLeafWindowCount (P n) (e n i)
                ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B)
                (poissonLocalizationTolerance (W n) (W n*L n)) A ∂matrixLaw (W n) (L n))
              atTop (𝓝 (p i*volume.real B))

set_option maxHeartbeats 2800000 in
theorem bulkPeriodicRightLeafWindowMeanLimit_of_mass_counts_mean
    (hMass : BulkPeriodicPartitionWindowEigenvectorMass)
    (hCounts : BulkPoissonBorelWindowCountVariationLimit matrixLaw bulkMeanDensityLimit)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicRightLeafWindowMeanLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e p hp z hz B hB hBb i s
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  let μ n := matrixLaw (W n) (L n)
  let E n := periodicRightLeafWindowReadoutFailure (W:=W n) (P n) (U n) (ε n)
  let F n := periodicRightLeafWindowCount (W:=W n) (P n) (e n i) (U n) (ε n)
  let H n := rightEigenlineWindowBlockSetMass (W:=W n) (U n) ((P n).leafBlocks (e n i))
  let K n := scaledBandWindowCount (W:=W n) (L:=L n) (s n) (z n) B
  have hU n : MeasurableSet (U n) := ((measurable_id.sub_const (z n)).const_mul (s n:ℂ)) hB
  have hTag n : ∀ A : BandMatrix (W n) (L n),(eigenvalueCountIn A (U n):ℝ)=(K n A:ℝ) :=
    eigenvalueCountIn_unfolded_window_preimage (s n) (z n) B
  have hε n : 0<ε n := (poissonLocalizationTolerance_pos_lt_half (hW n)
    ((by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n))))).1
  have hM n : Fintype.card (P n).Leaf≤Fintype.card I := (Fintype.card_congr (e n)).symm.le
  have hBad := hMass δ hδ hδ' W L hW hL hN hScale P (Fintype.card I) hM z hz B hB hBb
  have hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hBad
    apply Eventually.of_forall
    intro n
    exact ENNReal.toReal_mono (measure_ne_top (μ n) _)
      (measure_mono_ae (ae_periodicRightLeafWindowReadoutFailure_le_partitionFailure (W:=W n)
        (hW n) (P n) (U n) (ε n)))
  have hRare := tendsto_setIntegral_scaledBandWindowCount_of_rare_events matrixLaw bulkMeanDensityLimit
    hCounts hMean hδ hδ' W L hW hL hN hScale z hz hB hBb E hE
  have hExp := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  have hMassMean : Tendsto (fun n ↦ ∫ A,H n A ∂μ n) atTop (𝓝 (p i*volume.real B)) := by
    apply ((hp i).mul hExp).congr'
    apply Eventually.of_forall
    intro n
    change _=∫ A,rightEigenlineWindowBlockSetMass (U n) ((P n).leafBlocks (e n i)) A ∂μ n
    rw [integral_rightEigenlineWindowBlockSetMass (hW n) ((by decide : 0<4).trans_le (hL n))
      (hU n),OpenPathPartition.card_leafBlocks]
    simp_rw [hTag]
    rfl
  have hErr := (tendsto_poissonLocalizationTolerance W (fun n ↦ W n*L n) hScale).mul hExp
  have hErr' := hErr.add hRare
  have hDiff : Tendsto (fun n ↦ (∫ A,F n A ∂μ n)-(∫ A,H n A ∂μ n)) atTop (𝓝 0) := by
    rw [zero_mul,zero_add] at hErr'
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [(tendsto_order.mp hErr').2 η hη] with n hn
    rw [Real.dist_eq,sub_zero]
    have h := abs_integral_periodicRightLeafWindowCount_sub_mass_le (μ n) (P n) (e n i) (hU n) (hε n).le
    simp_rw [hTag] at h
    exact h.trans_lt hn
  simpa only [sub_add_cancel,zero_add] using hDiff.add hMassMean

end NHBandPoisson
