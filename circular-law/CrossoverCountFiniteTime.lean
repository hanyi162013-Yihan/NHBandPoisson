module

public import CrossoverCountInterpolation
public import NHBandPoisson.GinibreReferenceDiskCountLowerTail

/-! The count law of the finite-time family, including time zero, is
continuous in Wasserstein distance for any finite family of bounded
Borel sets. We compute the reference first moment from the factorial
identity of order one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem lintegral_ginibreReferenceLaw_windowCount {B : Set ℂ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    (∫⁻ p,(planarVagueWindowCount B p:ℝ≥0∞) ∂(ginibreReferenceLaw:Measure PlanarVagueMeasure))=
      ENNReal.ofReal (volume.real B*Real.pi⁻¹) := by
  let σ := (volume : Measure ℂ).restrict B
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure))
  obtain ⟨P,hMap,hFactors⟩ := hasGinibreWindowLaws_ginibreReferenceLaw B hB hb
  obtain ⟨hi,h⟩ := (hFactors 1 one_pos).integral_choose
  simp only [Nat.choose_one_right,Nat.factorial_one,Nat.cast_one,div_one,ginibreFactorialDensity_one] at h hi
  have hArea : (windowTupleMeasure σ 1).real univ=volume.real B := by
    unfold windowTupleMeasure Measure.real σ
    rw [Measure.pi_univ,Fin.prod_univ_one,Measure.restrict_apply_univ]
  rw [integral_const,smul_eq_mul,hArea] at h
  let F (p : PlanarVagueMeasure) := (planarVagueWindowCount univ p:ℝ≥0∞)
  have hm : Measurable F := (measurable_of_countable (fun n : ℕ ↦ (n:ℝ≥0∞))).comp
    (measurable_planarVagueWindowCount MeasurableSet.univ)
  have he (p : PlanarVagueMeasure) : (planarVagueWindowCount B p:ℝ≥0∞)=F (p.restrict B) := by
    change (⌊(p.measure B).toReal⌋₊:ℝ≥0∞)=(⌊((p.measure.restrict B) univ).toReal⌋₊:ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
  simp_rw [he]
  rw [← lintegral_map hm (PlanarVagueMeasure.measurable_restrict hB),← hMap,
    lintegral_map hm FinitePlanarPoisson.continuous_configuration.measurable,
    ← h,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  apply lintegral_congr
  intro q
  change (⌊((FinitePlanarPoisson.configuration q).measure univ).toReal⌋₊:ℝ≥0∞)=_
  rw [FinitePlanarPoisson.measure_configuration_univ_eq_count,ENNReal.toReal_natCast,
    Nat.floor_natCast,ENNReal.ofReal_natCast]

theorem crossoverCountFirstMoment_finiteTime (s : ℝ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw (crossoverFiniteTimeLaw s) B hB:Measure V)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := by
  unfold crossoverFiniteTimeLaw
  split_ifs with hs
  · exact crossoverCountFirstMoment_critical hs hB hb
  · rw [crossoverCountFirstMoment_readout]
    exact Finset.sum_congr rfl fun i _ ↦ lintegral_ginibreReferenceLaw_windowCount (hB i) (hb i)

theorem tendsto_crossoverFiniteTimeLaw_window (s : ℕ→ℝ) {t : ℝ} (ht : 0≤t)
    (h : Tendsto s atTop (𝓝 t)) {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ crossoverWindowDistance B (crossoverFiniteTimeLaw (s n))
      (crossoverFiniteTimeLaw t)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_contra hFail
  have hF := not_eventually.mp hFail
  have hPos : ∃ᶠ n in atTop,0<s n ∧
      ¬dist (crossoverWindowDistance B (crossoverFiniteTimeLaw (s n))
        (crossoverFiniteTimeLaw t)) 0<ε := by
    rcases ht.eq_or_lt with h0 | hpos
    · subst t
      refine hF.mono fun n hn ↦ ⟨?_,hn⟩
      by_contra hn'
      apply hn
      simp only [crossoverFiniteTimeLaw,dite_eq_right hn',lt_self_iff_false,dite_false,
        crossoverWindowDistance,tvDist_self,dist_self,hε]
    · exact ((h.eventually (lt_mem_nhds hpos)).and_frequently hF)
  obtain ⟨φ,hφ,hBad⟩ := exists_seq_forall_of_frequently hPos
  have hφ' (n) := (hBad n).1
  have hLim : Tendsto (fun n ↦ crossoverWindowDistance B (crossoverFiniteTimeLaw (s (φ n)))
      (crossoverFiniteTimeLaw t)) atTop (𝓝 0) := by
    simp_rw [fun n ↦ show crossoverFiniteTimeLaw (s (φ n))=crossoverCenterPointProcessLaw (hφ' n)
      from dite_eq_left (hφ' n)]
    rcases ht.eq_or_lt with h0 | hpos
    · subst t
      rw [show crossoverFiniteTimeLaw 0=ginibreReferenceLaw from dite_eq_right (lt_irrefl _)]
      exact tendsto_tvDist_crossoverCenterPointProcessLaw_ginibre (s ∘ φ) hφ' (h.comp hφ) hB hb
    · rw [show crossoverFiniteTimeLaw t=crossoverCenterPointProcessLaw hpos from dite_eq_left hpos]
      exact tendsto_tvDist_crossoverCenterPointProcessLaw_aspect (s ∘ φ) hφ' hpos (h.comp hφ) hB hb
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hLim ε hε).exists
  exact (hBad n).2 hn

theorem eventually_exists_crossoverCountCoupling_finiteTime
    (s : ℕ→ℝ) {t : ℝ} (ht : 0≤t) (h : Tendsto s atTop (𝓝 t))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),
      Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverFiniteTimeLaw (s n)) B hB:Measure V) ∧
      Γ.map Prod.snd=(crossoverCountReadoutLaw (crossoverFiniteTimeLaw t) B hB:Measure V) ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)<ENNReal.ofReal ε := by
  let μ u := (crossoverCountReadoutLaw (crossoverFiniteTimeLaw u) B hB:Measure V)
  have hLim := tendsto_crossoverCountReadout_of_window (fun n ↦ crossoverFiniteTimeLaw (s n))
    (crossoverFiniteTimeLaw t) hB (tendsto_crossoverFiniteTimeLaw_window s ht h
      (MeasurableSet.iUnion hB) (Bornology.isBounded_iUnion.mpr hb))
  have hM (u) : crossoverCountFirstMoment (μ u)=∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) :=
    crossoverCountFirstMoment_finiteTime u hB hb
  refine eventually_exists_crossoverCountCoupling_of_firstMoments (fun n ↦ μ (s n)) (fun _ ↦ μ t)
    (μ t) ?_ (fun _ ↦ ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hLim (by simp))
      (fun _ ↦ tendsto_const_nhds) ?_ tendsto_const_nhds hε
  · rw [hM]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  · simp_rw [hM]
    exact tendsto_const_nhds

end NHBandPoisson
