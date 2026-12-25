module

public import CrossoverPoissonCountEndpoint
public import NHBandPoisson.PoissonFullRangeWindowMean
public import NHBandPoisson.PoissonPrescribedTraceGrowingWindow
public import NHBandPoisson.PartitionWindowMomentPoissonError
public import NHBandPoisson.BorelWindowDilationArea

/-! Count-vector conclusions of Theorem 1.3 for moving centers. The
windows may be any bounded continuity sets, disjoint up to null sets. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem ae_scaledBand_windowMass_eq_count {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    ∀ᵐ x ∂(scaledBandSpectralPointProcessLaw (matrixLaw W L) s z:Measure PlanarVagueMeasure),
      x.measure.real B=(planarVagueWindowCount B x:ℝ) := by
  let X (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  change ∀ᵐ x ∂(matrixLaw W L).map (PlanarVagueMeasure.ofFinite ∘ X),_
  apply (ae_map_iff (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX).aemeasurable
    (measurableSet_eq_fun (PlanarVagueMeasure.measurable_borelMass hB).ennreal_toReal
      ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (measurable_planarVagueWindowCount hB)))).mpr
  apply ae_of_all
  intro A
  change ((PlanarVagueMeasure.ofFinite (X A)).measure B).toReal=
    (⌊((PlanarVagueMeasure.ofFinite (X A)).measure B).toReal⌋₊:ℝ)
  rw [measure_ofFinite_eq_windowCount _ hB,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem crossoverCountFirstMoment_scaledBand {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw
      (scaledBandSpectralPointProcessLaw (matrixLaw W L) s z) B hB:Measure V)=
      ∑ i,ENNReal.ofReal (∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂matrixLaw W L) := by
  rw [crossoverCountFirstMoment_readout]
  apply Finset.sum_congr rfl
  intro i _
  let X (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  change (∫⁻ p,(planarVagueWindowCount (B i) p:ℝ≥0∞)
    ∂(matrixLaw W L).map (PlanarVagueMeasure.ofFinite ∘ X))=_
  have hm : Measurable (fun p ↦ (planarVagueWindowCount (B i) p:ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n:ℝ≥0∞))).comp (measurable_planarVagueWindowCount (hB i))
  rw [lintegral_map hm
      (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX),
    ofReal_integral_eq_lintegral_ofReal (integrable_scaledBandWindowCount_real _ s z (hB i))
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  apply lintegral_congr
  intro A
  change (⌊((PlanarVagueMeasure.ofFinite (X A)).measure (B i)).toReal⌋₊:ℝ≥0∞)=_
  rw [measure_ofFinite_eq_windowCount _ (hB i),ENNReal.toReal_natCast,Nat.floor_natCast,
    ENNReal.ofReal_natCast]
  rfl

theorem eventually_exists_scaledBand_poissonCountCoupling {W L : ℕ→ℕ}
    (s : ℕ→ℝ) (z : ℕ→ℂ) (p : Ioi (0:ℝ))
    (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n))
      atTop (𝓝 (proportionalPlanarPoissonLaw p)))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    (hMeans : ∀ i,Tendsto (fun n ↦ ∫ A,(scaledBandWindowCount (s n) (z n) (B i) A:ℝ)
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (volume.real (B i)*(p:ℝ))))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((p:ℝ).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε := by
  let P n := scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n)
  have hm : Tendsto (fun n ↦ crossoverCountFirstMoment (crossoverCountReadoutLaw (P n) B hB:Measure V))
      atTop (𝓝 (∑ i,ENNReal.ofReal (volume.real (B i)*(p:ℝ)))) := by
    simp_rw [P,crossoverCountFirstMoment_scaledBand]
    exact tendsto_finsetSum _ fun i _ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hMeans i)
  filter_upwards [eventually_exists_poissonCountCoupling_of_weak_and_means P p hWeak hB hb hNull hDis
    (fun n i ↦ ae_scaledBand_windowMass_eq_count (s n) (z n) (hB i)) hm hε] with n hn
  obtain ⟨Γ,h₁,h₂,hcost⟩ := hn
  exact ⟨Γ,h₁.trans (map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector
    _ (s n) (z n) B hB),h₂,hcost⟩

/-- At the density-dependent scale, convergence to unit-intensity counts in W₁. -/
theorem poisson_expanded_counts_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) B ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε := by
  have hWeak := ((poisson_expanded_processes_of_path_estimates hOne hMultiple hCompare
    hδ hδ' hW hL h).2 z hz).1
  let p : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
  have hp : proportionalPlanarPoissonLaw p=unitPlanarPoissonLaw := by
    rw [proportionalPlanarPoissonLaw,show inverseSqrtScale p=⟨1,zero_lt_one⟩ by
      ext; simp [p,inverseSqrtScale],dilatedPlanarLaw_one]
  rw [← hp] at hWeak
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  obtain ⟨c,hc,hLower⟩ := exists_bulkMeanDensityLimit_lower hδ hδ'
  have hMeans (i : I) : Tendsto (fun n ↦ ∫ A,(scaledBandWindowCount (s n) (z n) (B i) A:ℝ)
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (volume.real (B i)*(p:ℝ))) := by
    obtain ⟨K,hK,hBK⟩ := (hb i).subset_ball_lt 0 (0:ℂ)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [poissonFullRange_unfoldedWindowMean hOne growingWidthBulkDensityRate
      hδ hδ' hc hLower hW hL h hK.le hη] with n hn
    rw [show (p:ℝ)=1 from rfl,mul_one,Real.dist_eq]
    exact hn _ (hz n) _ (hB i) (hBK.trans ball_subset_closedBall)
  simpa only [p,Real.toNNReal_one,one_mul] using
    eventually_exists_scaledBand_poissonCountCoupling (W:=W) (L:=L) s z p hWeak hB hb hNull hDis hMeans hε

/-- Moving to the usual √N scale uses uniformity over *all* subwindows
of the microscopic disk. No shape regularity of the rescaled windows is needed. -/
theorem poisson_expanded_sqrtSize_windowMean
    (hOne : PoissonNearOnePoint)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hGrow : Tendsto W atTop atTop) {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ∫ A,(scaledBandWindowCount (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B A:ℝ)
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (volume.real B*Real.pi⁻¹)) := by
  let ν n := bulkMeanDensityLimit (W n) (z n)
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let s n := Real.sqrt (N n*ν n)
  let r n := (Real.sqrt (ν n))⁻¹
  let m n := ∫ A,(scaledBandWindowCount (Real.sqrt (N n)) (z n) B A:ℝ) ∂matrixLaw (W n) (L n)
  obtain ⟨K,hK,hBK⟩ := hb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨c,hc,hLower⟩ := exists_bulkMeanDensityLimit_lower hδ hδ'
  have hν : Tendsto ν atTop (𝓝 Real.pi⁻¹) :=
    tendsto_bulkDensity_of_growingWidthRate growingWidthBulkDensityRate hδ hδ' hGrow hz
  have hDiff : Tendsto (fun n ↦ m n-volume.real B*ν n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [poissonFullRange_unfoldedWindowMean hOne growingWidthBulkDensityRate
      hδ hδ' hc hLower hW hL h (show 0≤2*K by positivity) hε,
      hν.eventually (gt_mem_nhds (inv_lt_one_of_one_lt₀ (show 1<Real.pi by linarith [Real.pi_gt_three])))] with n hn hν₁
    have hν₀ : 0<ν n := hc.trans_le (hLower _ (hW n) _ (hz n))
    have hr : 0<r n := inv_pos.mpr (Real.sqrt_pos_of_pos hν₀)
    have hr' : 1/2≤r n := by
      apply (show (1:ℝ)/2≤1 by norm_num).trans
      exact (one_le_inv₀ (Real.sqrt_pos_of_pos hν₀)).mpr (by
        simpa using Real.sqrt_le_sqrt hν₁.le)
    have hs : Real.sqrt (N n)=r n*s n := by
      unfold s r
      have hn₀ : 0≤N n := by unfold N; positivity
      rw [Real.sqrt_mul hn₀,mul_left_comm,inv_mul_cancel₀ (Real.sqrt_pos_of_pos hν₀).ne',mul_one]
    have he := hn (z n) (hz n) _ (measurable_const_smul (r n) hB)
      (smul_preimage_subset_closedBall hr' (hBK.trans ball_subset_closedBall))
    rw [volumeReal_smul_preimage hr hB,show (r n^2)⁻¹=ν n by
      rw [show r n=(Real.sqrt (ν n))⁻¹ from rfl,inv_pow,inv_inv,Real.sq_sqrt hν₀.le],mul_comm (ν n)] at he
    rw [Real.dist_eq,sub_zero]
    unfold m
    simp_rw [hs,scaledBandWindowCount_mul_scale]
    exact he
  have ht := hDiff.add (hν.const_mul (volume.real B))
  simpa only [sub_add_cancel,zero_add] using ht

/-- Count vectors at √N converge in W₁ to independent Poisson variables
with means given by area divided by π whenever the widths diverge. -/
theorem poisson_expanded_sqrtSize_counts_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hGrow : Tendsto W atTop atTop) {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε := by
  have hWeak := ((poisson_expanded_processes_of_path_estimates hOne hMultiple hCompare
    hδ hδ' hW hL h).2 z hz).2 hGrow
  exact eventually_exists_scaledBand_poissonCountCoupling (W:=W) (L:=L)
    (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) z ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
    hWeak hB hb hNull hDis
    (fun i ↦ poisson_expanded_sqrtSize_windowMean hOne hδ hδ' hW hL h hGrow hz (hB i) (hb i)) hε

end NHBandPoisson
