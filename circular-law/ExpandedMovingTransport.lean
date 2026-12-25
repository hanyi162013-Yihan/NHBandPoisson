module

public import ExpandedBorelTransport
public import ExpandedRegionReadout
public import NHBandPoisson.PoissonRateVariation

/-! Section 7.3. Joint counts in bounded Borel windows at a moving
Poisson intensity. The membership regions allow arbitrary overlaps. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

open PlanarPoissonSample

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- Changing the intensity changes the joint count probabilities by at
most the sum of the changes in the rates of the disjoint regions. -/
theorem abs_expandedPoissonRegionLaw_sub_le (p q : Ioi (0:ℝ)) (B : I → Set ℂ) (S : Set V) :
    |(expandedPoissonRegionLaw p B).real S - (expandedPoissonRegionLaw q B).real S| ≤
      |(p:ℝ) - (q:ℝ)| * ∑ J : WindowMembershipPatterns I, volume.real (windowMembershipRegion B J.val) := by
  let rate (r : Ioi (0:ℝ)) (J : WindowMembershipPatterns I) :=
    (r:ℝ).toNNReal * (volume (windowMembershipRegion B J.val)).toNNReal
  have h := abs_poissonCountVectorLaw_real_sub_le_rate_difference (rate p) (rate q)
    (windowCountsOfMembershipCounts ⁻¹' S)
  have hm : Measurable (@windowCountsOfMembershipCounts I _) := Measurable.of_discrete
  unfold expandedPoissonRegionLaw Measure.real
  rw [Measure.map_apply hm S.to_countable.measurableSet, Measure.map_apply hm S.to_countable.measurableSet]
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [rate, NNReal.coe_mul, Real.coe_toNNReal _ p.property.le, Real.coe_toNNReal _ q.property.le,
    ← sub_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  rfl

theorem tendstoUniformly_expandedPoissonRegionLaw (p : Ioi (0:ℝ)) (q : ℕ → Ioi (0:ℝ))
    (hq : Tendsto q atTop (𝓝 p)) (B : I → Set ℂ) :
    TendstoUniformly (fun n S ↦ (expandedPoissonRegionLaw (q n) B).real S)
      (fun S ↦ (expandedPoissonRegionLaw p B).real S) atTop := by
  let C := ∑ J : WindowMembershipPatterns I, volume.real (windowMembershipRegion B J.val)
  have ht : Tendsto (fun n ↦ (q n:ℝ)) atTop (𝓝 (p:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq
  have he : Tendsto (fun n ↦ |(q n:ℝ) - (p:ℝ)| * C) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using (ht.sub_const (p:ℝ)).abs.mul_const C
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp he).2 ε hε] with n hn S
  rw [dist_comm, Real.dist_eq]
  exact (abs_expandedPoissonRegionLaw_sub_le (q n) p B S).trans_lt hn

omit [Fintype I] in
private theorem tendsto_atoms_of_uniform_real
    (μ : ℕ → Measure V) (ν : Measure V) [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (htv : TendstoUniformly (fun n S ↦ (μ n).real S) (fun S ↦ ν.real S) atTop) (v : V) :
    Tendsto (fun n ↦ μ n {v}) atTop (𝓝 (ν {v})) := by
  have ht : Tendsto (fun n ↦ (μ n).real {v}) atTop (𝓝 (ν.real {v})) := htv.tendsto_at {v}
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top ν {v}),
    ofReal_measureReal (measure_ne_top (μ _) {v})] using h

variable {W L : ℕ → ℕ} (s : ℕ → ℝ) (z : ℕ → ℂ) (p : Ioi (0:ℝ))
  (q : ℕ → Ioi (0:ℝ)) (hq : Tendsto q atTop (𝓝 p))
  (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n))
    atTop (𝓝 (proportionalPlanarPoissonLaw p)))
  {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
  (hMeans : ∀ U : Set ℂ, MeasurableSet U → Bornology.IsBounded U →
    Tendsto (fun n ↦ ∫ A, (scaledBandWindowCount (s n) (z n) U A : ℝ) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (volume.real U * (p:ℝ))))

include hq hWeak hB hb hMeans in
/-- A direct coupling with the Poisson counts at the current intensity.
The two sequences of laws share a limit in atoms and first moments. -/
theorem eventually_exists_scaledBand_poissonCountCoupling_moving {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Γ : Measure (V × V),
      Γ.map Prod.fst = scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B ∧
      Γ.map Prod.snd = expandedPoissonRegionLaw (q n) B ∧
      (∫⁻ v, crossoverCountTransportCost v ∂Γ) < ENNReal.ofReal ε := by
  let P n := scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n)
  let μ n := (crossoverCountReadoutLaw (P n) B hB : Measure V)
  let ρ n := expandedPoissonRegionLaw (q n) B
  let ν := expandedPoissonRegionLaw p B
  have htv : TendstoUniformly (fun n S ↦ (μ n).real S) (fun S ↦ ν.real S) atTop := by
    unfold ν
    rw [expandedPoissonRegionLaw_eq_readout p hB hb]
    exact tendstoUniformly_scaledBand_poissonReadout_borel s z p hWeak hB hb hMeans
  have hμ := tendsto_atoms_of_uniform_real μ ν htv
  have hρ := tendsto_atoms_of_uniform_real ρ ν (tendstoUniformly_expandedPoissonRegionLaw p q hq B)
  have he (r : Ioi (0:ℝ)) : crossoverCountFirstMoment (expandedPoissonRegionLaw r B) =
      ∑ i, ENNReal.ofReal (volume.real (B i) * (r:ℝ)) := by
    rw [expandedPoissonRegionLaw_eq_readout r hB hb, crossoverCountFirstMoment_proportional r hB hb]
  have hFin : crossoverCountFirstMoment ν ≠ ∞ := by
    rw [he p]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  have hMomentμ : Tendsto (fun n ↦ crossoverCountFirstMoment (μ n)) atTop
      (𝓝 (crossoverCountFirstMoment ν)) := by
    rw [he p]
    simp_rw [μ, P, crossoverCountFirstMoment_scaledBand]
    exact tendsto_finsetSum _ fun i _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hMeans (B i) (hB i) (hb i))
  have hMomentρ : Tendsto (fun n ↦ crossoverCountFirstMoment (ρ n)) atTop
      (𝓝 (crossoverCountFirstMoment ν)) := by
    have ht : Tendsto (fun n ↦ (q n:ℝ)) atTop (𝓝 (p:ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hq
    simp_rw [ρ, ν, he]
    exact tendsto_finsetSum _ fun i _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul (volume.real (B i)))
  filter_upwards [eventually_exists_crossoverCountCoupling_of_firstMoments μ ρ ν hFin
    hμ hρ hMomentμ hMomentρ hε] with n hn
  obtain ⟨Γ,h₁,h₂,hcost⟩ := hn
  exact ⟨Γ,h₁.trans (map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector
    _ (s n) (z n) B hB), h₂, hcost⟩

include hq hWeak hB hb hMeans in
theorem scaledBand_poissonCountWasserstein_moving :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B)
      (expandedPoissonRegionLaw (q n) B)) atTop (𝓝 0) :=
  countWassersteinOne_tendsto fun _ hε ↦
    eventually_exists_scaledBand_poissonCountCoupling_moving s z p q hq hWeak hB hb hMeans hε

end NHBandPoisson
