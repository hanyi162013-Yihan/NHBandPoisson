module

public import PoissonFullRange
public import CrossoverCountFiniteTime

/-! Corollary 16.2, continuity of count laws in W₁. We use extended
nonnegative reals as the time space. The law at infinity comes from
counting the Poisson process itself, including along sequences which
visit infinity infinitely often. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

/-- The whole crossover family with both endpoints included. -/
def crossoverExtendedTimeLaw (s : ℝ≥0∞) : ProbabilityMeasure PlanarVagueMeasure :=
  if s=∞ then piInversePlanarPoissonLaw else crossoverFiniteTimeLaw s.toReal

@[simp] theorem crossoverExtendedTimeLaw_top :
    crossoverExtendedTimeLaw ∞=piInversePlanarPoissonLaw :=
  ite_eq_left rfl

theorem crossoverExtendedTimeLaw_of_ne_top {s : ℝ≥0∞} (hs : s≠∞) :
    crossoverExtendedTimeLaw s=crossoverFiniteTimeLaw s.toReal :=
  ite_eq_right hs

theorem crossoverExtendedTimeLaw_ofReal {s : ℝ} (hs : 0 ≤ s) :
    crossoverExtendedTimeLaw (ENNReal.ofReal s)=crossoverFiniteTimeLaw s := by
  rw [crossoverExtendedTimeLaw_of_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hs]

@[simp] theorem crossoverExtendedTimeLaw_zero :
    crossoverExtendedTimeLaw 0=ginibreReferenceLaw := by
  rw [crossoverExtendedTimeLaw_of_ne_top ENNReal.zero_ne_top,ENNReal.toReal_zero]
  exact dite_eq_right (lt_irrefl _)

@[simp] theorem countWassersteinOne_self {J : Type*} [Fintype J] (μ : Measure (J → ℕ)) :
    countWassersteinOne μ μ=0 := by
  let d (v : J → ℕ) := (v,v)
  have hd : Measurable d := Measurable.of_discrete
  refine bot_unique ((countWassersteinOne_le (μ.map d) ?_ ?_).trans_eq ?_)
  · rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hd]
    exact Measure.map_id
  · rw [lintegral_map measurable_crossoverCountTransportCost hd]
    simp [d,crossoverCountTransportCost,crossoverCountVectorCost]

variable {I : Type} [Fintype I] {B : I→Set ℂ}
local notation "V" => I → ℕ

theorem crossoverCountFirstMoment_extendedTime (s : ℝ≥0∞)
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    crossoverCountFirstMoment (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB:Measure V)=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := by
  by_cases hs : s=∞
  · rw [hs,crossoverExtendedTimeLaw_top]
    exact crossoverCountFirstMoment_piInverse hB hb
  rw [crossoverExtendedTimeLaw_of_ne_top hs]
  exact crossoverCountFirstMoment_finiteTime _ hB hb

/-- The transport distance is finite for every pair of times, even for
overlapping windows with no condition on their boundaries. -/
theorem countWassersteinOne_crossoverExtendedTimeLaw_lt_top (s t : ℝ≥0∞)
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    countWassersteinOne
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB:Measure V)
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw t) B hB:Measure V)<∞ := by
  obtain ⟨Γ,h₁,h₂,h⟩ := exists_crossoverCountCoupling_firstMoment_bound
    (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB:Measure V)
    (crossoverCountReadoutLaw (crossoverExtendedTimeLaw t) B hB:Measure V) ∅
  rw [crossoverCountFirstMoment_extendedTime s hB hb,crossoverCountFirstMoment_extendedTime t hB hb] at h
  refine (countWassersteinOne_le Γ h₁ h₂).trans_lt ((le_add_right le_rfl).trans_lt (h.trans_lt ?_))
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- For finite target time the windows may overlap and have arbitrary boundaries. -/
theorem tendsto_countWassersteinOne_crossover_finite {t : ℝ≥0∞} (ht : t≠∞)
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) :
    Tendsto (fun s ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB:Measure V)
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw t) B hB:Measure V)) (𝓝 t) (𝓝 0) := by
  rw [crossoverExtendedTimeLaw_of_ne_top ht]
  refine tendsto_nhds_iff_seq_tendsto.mpr fun s hs ↦ ?_
  have hr : Tendsto (fun n ↦ (s n).toReal) atTop (𝓝 t.toReal) :=
    (ENNReal.tendsto_toReal ht).comp hs
  have hu : Tendsto (fun n ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverFiniteTimeLaw (s n).toReal) B hB:Measure V)
      (crossoverCountReadoutLaw (crossoverFiniteTimeLaw t.toReal) B hB:Measure V)) atTop (𝓝 0) :=
    countWassersteinOne_tendsto fun _ he ↦
      eventually_exists_crossoverCountCoupling_finiteTime _ ENNReal.toReal_nonneg hr hB hb he
  apply hu.congr'
  filter_upwards [hs.eventually_lt_const (lt_top_iff_ne_top.mpr ht)] with n hn
  rw [Function.comp_apply,crossoverExtendedTimeLaw_of_ne_top hn.ne]

/-- On disjoint windows the joint count law at infinity is a product
of the prescribed Poisson laws. -/
theorem crossoverCountReadoutLaw_piInverse_product
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0) :
    (crossoverCountReadoutLaw piInversePlanarPoissonLaw B hB:Measure V)=
      Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal)) :=
  proportionalPoisson_countLaw_product ⟨Real.pi⁻¹,inv_pos.mpr Real.pi_pos⟩ hB hb hDis

theorem tendsto_countWassersteinOne_crossover_poisson
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop)
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0) :
    Tendsto (fun n ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB:Measure V)
      (crossoverCountReadoutLaw piInversePlanarPoissonLaw B hB:Measure V)) atTop (𝓝 0) := by
  rw [crossoverCountReadoutLaw_piInverse_product hB hb hDis]
  exact (expanded_theorem1_8c τ hτ ht).2 B hB hb hNull hDis

/-- Corollary 16.2, continuity on the closed extended time interval.
This includes convergence along times that equal an endpoint infinitely
often, without any assumption on the direction of approach. -/
theorem tendsto_countWassersteinOne_crossoverExtendedTimeLaw (t : ℝ≥0∞)
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0) :
    Tendsto (fun s ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB:Measure V)
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw t) B hB:Measure V)) (𝓝 t) (𝓝 0) := by
  by_cases ht : t=∞
  · subst t
    refine tendsto_order.mpr ⟨fun _ ha ↦ False.elim (not_lt_of_ge bot_le ha),fun ε hε ↦ ?_⟩
    by_contra h
    obtain ⟨s,hs,hBad⟩ := exists_seq_forall_of_frequently
      ((not_eventually.mp h).and_eventually (lt_mem_nhds (show (0:ℝ≥0∞)<∞ from ENNReal.zero_lt_top)))
    have hfin (n) : s n≠∞ := by
      intro hn
      apply (hBad n).1
      rw [hn,countWassersteinOne_self]
      exact hε
    let τ (n : ℕ) := (s n).toReal
    have hτ (n) : 0<τ n := ENNReal.toReal_pos (hBad n).2.ne' (hfin n)
    have hLim : Tendsto τ atTop atTop :=
      ENNReal.tendsto_ofReal_nhds_top.mp (hs.congr fun n ↦ (ENNReal.ofReal_toReal (hfin n)).symm)
    obtain ⟨n,hn⟩ := ((tendsto_countWassersteinOne_crossover_poisson
      τ hτ hLim hB hb hNull hDis).eventually_lt_const hε).exists
    apply (hBad n).1
    rw [crossoverExtendedTimeLaw_top,crossoverExtendedTimeLaw_of_ne_top (hfin n),
      show crossoverFiniteTimeLaw (s n).toReal=crossoverCenterPointProcessLaw (hτ n)
        from dite_eq_left (hτ n)]
    exact hn
  exact tendsto_countWassersteinOne_crossover_finite ht hB hb

end NHBandPoisson
