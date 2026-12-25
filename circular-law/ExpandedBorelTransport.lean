module

public import PoissonExpandedCounts
public import NHBandPoisson.PoissonCountWasserstein

/-! Section 7.3. Joint count convergence on arbitrary bounded Borel
windows. We control the probability of a change in the count vector by
the mean count on the union of the symmetric differences. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal symmDiff

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

theorem abs_proportionalPoisson_countReadout_sub_le (p : Ioi (0:ℝ))
    {B D : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hD : ∀ i, MeasurableSet (D i))
    {U : Set ℂ} (hU : MeasurableSet U) (hu : Bornology.IsBounded U)
    (hSub : ∀ i, B i ∆ D i ⊆ U) (S : Set V) :
    |(crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure V).real S -
      (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) D hD : Measure V).real S| ≤
      volume.real U * (p:ℝ) := by
  let r := inverseSqrtScale p
  let T (z : ℂ) := (r:ℝ) • z
  have hT : Measurable T := measurable_const_smul _
  have hs : ((r:ℝ)^2)⁻¹ = (p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹ = _
    rw [inv_pow, inv_inv, Real.sq_sqrt p.property.le]
  have hin (i : I) : (T ⁻¹' B i) ∆ (T ⁻¹' D i) ⊆ T ⁻¹' U := by
    rw [← preimage_symmDiff]
    exact preimage_mono (hSub i)
  have h := PlanarPoissonSample.abs_borelWindowCountVectorLaw_sub_le_area
    (fun i ↦ hT (hB i)) (fun i ↦ hT (hD i)) (hT hU)
    (isBounded_smul_preimage_of_pos r.property hu) hin S
  change |((proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure).map
    (planarVagueWindowCountVector B)).real S -
    ((proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure).map
      (planarVagueWindowCountVector D)).real S| ≤ _
  rw [proportionalPlanarPoissonLaw, map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector _ B hB,
    map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector _ D hD]
  exact h.trans_eq ((volumeReal_smul_preimage r.property hU).trans (by rw [hs, mul_comm]))

variable {W L : ℕ → ℕ} (s : ℕ → ℝ) (z : ℕ → ℂ) (p : Ioi (0:ℝ))
  (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n))
    atTop (𝓝 (proportionalPlanarPoissonLaw p)))
  {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
  (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0)
  (hMeans : ∀ U : Set ℂ, MeasurableSet U → Bornology.IsBounded U →
    Tendsto (fun n ↦ ∫ A, (scaledBandWindowCount (s n) (z n) U A : ℝ) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (volume.real U * (p:ℝ))))

include hWeak hb hMeans in
/-- The compact approximation is made before taking the limit. For each
tolerance we only need convergence of the mean on one fixed error set. -/
theorem tendstoUniformly_scaledBand_poissonReadout_borel :
    TendstoUniformly (fun n S ↦ (crossoverCountReadoutLaw
      (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n)) B hB : Measure V).real S)
      (fun S ↦ (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure V).real S)
      atTop := by
  classical
  obtain ⟨R,_,hR⟩ := (Bornology.isBounded_iUnion.mpr hb).subset_ball_lt 0 (0:ℂ)
  have hSub (i : I) := (subset_iUnion B i).trans hR
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hp : 0 < (p:ℝ) := p.property
  obtain ⟨D,hD,hNull,hSubD,hSmall⟩ := exists_windowFamily_compactApproximation hB hSub
    (by positivity : 0 < ε/3/(p:ℝ))
  let U := ⋃ i, B i ∆ D i
  have hDm (i : I) := (hD i).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i ↦ (hB i).symmDiff (hDm i)
  have hu : Bornology.IsBounded U := isBounded_ball.subset (iUnion_subset fun i ↦
    symmDiff_subset_union.trans (union_subset (hSub i) (hSubD i)))
  have hIn (i : I) : B i ∆ D i ⊆ U := subset_iUnion (fun i ↦ B i ∆ D i) i
  have hlt : volume.real U * (p:ℝ) < ε/3 := (lt_div_iff₀ hp).mp hSmall
  let P n := scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n)
  let Q := proportionalPlanarPoissonLaw p
  let μ n := (crossoverCountReadoutLaw (P n) D hDm : Measure V)
  let ν := (crossoverCountReadoutLaw Q D hDm : Measure V)
  have hAtoms (k : V) : Tendsto (fun n ↦ (μ n).real {k}) atTop (𝓝 (ν.real {k})) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν {k})).comp
      (tendsto_countAtom_of_proportionalPoisson p hWeak hDm (fun i ↦ (hD i).isBounded) hNull
        (fun n i ↦ ae_scaledBand_windowMass_eq_count (s n) (z n) (hDm i)) k)
  have hVar := tendstoUniformly_discreteProbability_of_singletons μ ν hAtoms
  filter_upwards [(hMeans U hU hu).eventually_lt_const hlt,
    Metric.tendstoUniformly_iff.mp hVar (ε/3) (by positivity)] with n hn hv S
  have h₁ := (abs_proportionalPoisson_countReadout_sub_le p hB hDm hU hu hIn S).trans_lt hlt
  have h₂ := hv S
  have h₃ : |(crossoverCountReadoutLaw (P n) B hB : Measure V).real S - (μ n).real S| < ε/3 := by
    change |((P n:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)).real S -
      ((P n:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector D)).real S| < _
    unfold P
    rw [map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector _ _ _ _ hB,
      map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector _ _ _ _ hDm]
    exact (abs_scaledBandWindowCountVectorLaw_sub_le_mean _ _ _ hB hDm hU hIn S).trans_lt hn
  refine (dist_triangle _ (ν.real S) _).trans_lt
    ((add_le_add_right (dist_triangle _ ((μ n).real S) _) _).trans_lt ?_)
  rw [dist_comm ((μ n).real S), Real.dist_eq _ (ν.real S), Real.dist_eq _ ((μ n).real S)]
  exact (add_lt_add h₁ (add_lt_add h₂ h₃)).trans_eq (by ring)

include hWeak hb hMeans in
/-- Joint transport to the count vector of a single Poisson process.
The windows can overlap arbitrarily. -/
theorem eventually_exists_scaledBand_poissonReadoutCoupling_borel {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Γ : Measure (V × V),
      Γ.map Prod.fst = scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B ∧
      Γ.map Prod.snd = (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure V) ∧
      (∫⁻ v, crossoverCountTransportCost v ∂Γ) < ENNReal.ofReal ε := by
  let P n := scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n)) (s n) (z n)
  let μ n := (crossoverCountReadoutLaw (P n) B hB : Measure V)
  let ν := (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure V)
  have htv := tendstoUniformly_scaledBand_poissonReadout_borel s z p hWeak hB hb hMeans
  have hAtoms (v : V) : Tendsto (fun n ↦ μ n {v}) atTop (𝓝 (ν {v})) := by
    have ht : Tendsto (fun n ↦ (μ n).real {v}) atTop (𝓝 (ν.real {v})) := htv.tendsto_at {v}
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top ν {v}),
      ofReal_measureReal (measure_ne_top (μ _) {v})] using h
  have he : crossoverCountFirstMoment ν = ∑ i, ENNReal.ofReal (volume.real (B i) * (p:ℝ)) :=
    crossoverCountFirstMoment_proportional p hB hb
  have hFin : crossoverCountFirstMoment ν ≠ ∞ := by
    rw [he]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  have hMoment : Tendsto (fun n ↦ crossoverCountFirstMoment (μ n)) atTop
      (𝓝 (crossoverCountFirstMoment ν)) := by
    rw [he]
    simp_rw [μ, P, crossoverCountFirstMoment_scaledBand]
    exact tendsto_finsetSum _ fun i _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hMeans (B i) (hB i) (hb i))
  filter_upwards [eventually_exists_crossoverCountCoupling_of_firstMoments μ (fun _ ↦ ν) ν hFin
    hAtoms (fun _ ↦ tendsto_const_nhds) hMoment tendsto_const_nhds hε] with n hn
  obtain ⟨Γ,h₁,h₂,hcost⟩ := hn
  exact ⟨Γ,h₁.trans (map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector
    _ (s n) (z n) B hB), h₂, hcost⟩

include hWeak hb hMeans in
theorem scaledBand_poissonReadoutWasserstein_borel :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B)
      (crossoverCountReadoutLaw (proportionalPlanarPoissonLaw p) B hB : Measure V))
      atTop (𝓝 0) :=
  countWassersteinOne_tendsto fun _ hε ↦
    eventually_exists_scaledBand_poissonReadoutCoupling_borel s z p hWeak hB hb hMeans hε

include hWeak hB hb hDis hMeans in
/-- A coupling to independent Poisson variables for bounded Borel windows
disjoint up to null sets, at any limiting positive intensity. -/
theorem eventually_exists_scaledBand_poissonCountCoupling_borel {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Γ : Measure (V × V),
      Γ.map Prod.fst = scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B ∧
      Γ.map Prod.snd = Measure.pi (fun i ↦ poissonMeasure ((p:ℝ).toNNReal*(volume (B i)).toNNReal)) ∧
      (∫⁻ v, crossoverCountTransportCost v ∂Γ) < ENNReal.ofReal ε := by
  rw [← proportionalPoisson_countLaw_product p hB hb hDis]
  exact eventually_exists_scaledBand_poissonReadoutCoupling_borel s z p hWeak hB hb hMeans hε

include hWeak hB hb hDis hMeans in
/-- Count W₁ convergence with both spectral normalizations covered by
the choice of scale and limiting intensity. -/
theorem scaledBand_poissonCountWasserstein_borel :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) (s n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((p:ℝ).toNNReal*(volume (B i)).toNNReal))))
      atTop (𝓝 0) :=
  countWassersteinOne_tendsto fun _ hε ↦
    eventually_exists_scaledBand_poissonCountCoupling_borel s z p hWeak hB hb hDis hMeans hε

end NHBandPoisson
