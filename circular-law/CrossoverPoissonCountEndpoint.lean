module

public import CrossoverCountInterpolation
public import PoissonExpanded
public import NHBandPoisson.PoissonProportionalCountAtoms

/-! The count-vector clause of Theorem 1.8(c) follows from the vague
endpoint without any further estimate on the critical family. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem crossoverCountFirstMoment_proportional (p : Ioi (0:ℝ))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB:Measure V)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*(p:ℝ)) := by
  rw [crossoverCountFirstMoment_readout]
  apply Finset.sum_congr rfl
  intro i _
  have hfin : volume (B i)≠∞ :=
    ne_top_of_le_ne_top (hb i).isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  rw [← lintegral_map (measurable_of_countable (fun n : ℕ ↦ (n:ℝ≥0∞)))
    (measurable_planarVagueWindowCount (hB i)),
    map_proportionalPlanarPoissonLaw_planarVagueWindowCount _ (hB i) (hb i),
    lintegral_natCast_poissonMeasure,ENNReal.coe_mul,ENNReal.coe_toNNReal hfin,
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal hfin,mul_comm]
  rfl

/-- A reusable count transfer for any positive limiting Poisson intensity. -/
theorem eventually_exists_poissonCountCoupling_of_weak_and_means
    (P : ℕ→ProbabilityMeasure PlanarVagueMeasure)
    (p : Ioi (0:ℝ)) (hLim : Tendsto P atTop (𝓝 (proportionalPlanarPoissonLaw p)))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    (hNat : ∀ n i,∀ᵐ x ∂(P n:Measure PlanarVagueMeasure),
      x.measure.real (B i)=(planarVagueWindowCount (B i) x:ℝ))
    (hMean : Tendsto (fun n ↦ crossoverCountFirstMoment (crossoverCountReadoutLaw (P n) B hB:Measure V))
      atTop (𝓝 (∑ i,ENNReal.ofReal (volume.real (B i)*(p:ℝ)))))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (P n) B hB:Measure V) ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((p:ℝ).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε := by
  let Q := (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB:Measure V)
  have he : crossoverCountFirstMoment Q=∑ i,ENNReal.ofReal (volume.real (B i)*(p:ℝ)) :=
    crossoverCountFirstMoment_proportional p hB hb
  have hFin : crossoverCountFirstMoment Q≠∞ := by
    rw [he]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [← he] at hMean
  rw [← proportionalPoisson_countLaw_product p hB hb hDis]
  exact eventually_exists_crossoverCountCoupling_of_firstMoments
    (fun n ↦ (crossoverCountReadoutLaw (P n) B hB:Measure V)) (fun _ ↦ Q) Q hFin
    (tendsto_countAtom_of_proportionalPoisson p hLim hB hb hNull hNat)
    (fun _ ↦ tendsto_const_nhds) hMean tendsto_const_nhds hε

/-- At infinite time the exact intensity determines the first moments.
Only vague convergence is needed to upgrade to W₁ on continuity sets. -/
theorem crossover_poisson_count_endpoint_of_vague
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    (hLim : Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB:Measure V) ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε := by
  refine eventually_exists_poissonCountCoupling_of_weak_and_means
    (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩
    hLim hB hb hNull hDis ?_ ?_ hε
  · intro n i
    exact ((isCrossoverCenterPointProcessLaw (hτ n)).ae_windowMass_eq_count
      (hτ n) (hB i) (hb i)).mono fun _ h ↦ h.symm
  · simp_rw [fun n ↦ crossoverCountFirstMoment_critical (hτ n) hB hb]
    exact tendsto_const_nhds

theorem crossover_poisson_count_endpoint_of_path_estimates
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison)
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB:Measure V) ∧
      Γ.map Prod.snd=Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v,crossoverCountTransportCost v ∂Γ)<ENNReal.ofReal ε :=
  crossover_poisson_count_endpoint_of_vague τ hτ
    (crossover_poisson_endpoint_of_path_estimates hOne hMultiple hCompare τ hτ ht)
    hB hb hNull hDis hε

end NHBandPoisson
