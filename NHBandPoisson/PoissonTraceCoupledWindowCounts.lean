module

public import NHBandPoisson.PoissonTraceCoupledMarginals
public import NHBandPoisson.PoissonTraceCenteredObservables

/-! Counts of the original and centered configurations converge jointly
on compact windows whose boundaries have zero planar area. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def traceCoupledWindowCountReadout (B : I → Set ℂ) (D : J → Set ℂ)
    (p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure) : (I → ℕ) × (J → ℕ) :=
  (fun i ↦ ⌊p.2.1.measure.real (B i)⌋₊,fun j ↦ ⌊p.2.2.measure.real (D j)⌋₊)

omit [Fintype I] [Fintype J] in
theorem measurable_traceCoupledWindowCountReadout {B : I → Set ℂ} {D : J → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j)) :
    Measurable (traceCoupledWindowCountReadout B D) :=
  (measurable_pi_iff.mpr fun i ↦
    ((PlanarVagueMeasure.measurable_compactWindowMass (hB i)).comp measurable_snd.fst).nat_floor).prodMk
    (measurable_pi_iff.mpr fun j ↦
      ((PlanarVagueMeasure.measurable_compactWindowMass (hD j)).comp measurable_snd.snd).nat_floor)

def traceCoupledWindowCountEvent (B : I → Set ℂ) (D : J → Set ℂ)
    (k : (I → ℕ) × (J → ℕ)) : Set (ℂ × PlanarVagueMeasure × PlanarVagueMeasure) :=
  (fun p ↦ p.2.1) ⁻¹' planarWindowCountEvent B k.1 ∩ (fun p ↦ p.2.2) ⁻¹' planarWindowCountEvent D k.2

theorem traceCoupledWindowCountEvent_measure_eq_singleton
    (Q : ProbabilityMeasure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure))
    {B : I → Set ℂ} {D : J → Set ℂ} (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    (hInt : ∀ᵐ p ∂(Q : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      (∀ i, ∃ n : ℕ, p.2.1.measure.real (B i) = (n:ℝ)) ∧
      (∀ j, ∃ n : ℕ, p.2.2.measure.real (D j) = (n:ℝ)))
    (k : (I → ℕ) × (J → ℕ)) :
    ((Q.map (traceCoupledWindowCountReadout B D) : ProbabilityMeasure ((I → ℕ) × (J → ℕ))) :
      Measure ((I → ℕ) × (J → ℕ))) {k} =
        (Q : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)) (traceCoupledWindowCountEvent B D k) := by
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_traceCoupledWindowCountReadout hB hD) (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [hInt] with p hp
  apply propext
  choose a ha using hp.1
  choose b hb using hp.2
  have hRead : traceCoupledWindowCountReadout B D p = (a,b) := by
    apply Prod.ext
    · funext i
      dsimp only [traceCoupledWindowCountReadout]
      rw [ha i,Nat.floor_natCast]
    · funext j
      dsimp only [traceCoupledWindowCountReadout]
      rw [hb j,Nat.floor_natCast]
  change traceCoupledWindowCountReadout B D p ∈ ({k}:Set ((I → ℕ) × (J → ℕ))) ↔
    p.2.1 ∈ planarWindowCountEvent B k.1 ∧ p.2.2 ∈ planarWindowCountEvent D k.2
  rw [hRead,mem_singleton_iff,mem_planarWindowCountEvent_iff ha,mem_planarWindowCountEvent_iff hb]
  constructor
  · intro h
    exact ⟨fun i ↦ congrFun (congrArg Prod.fst h) i,fun j ↦ congrFun (congrArg Prod.snd h) j⟩
  · rintro ⟨hA,hB⟩
    exact Prod.ext (funext hA) (funext hB)

theorem ae_integer_compactWindowMass_unitPlanarPoissonLaw {B : I → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) :
    ∀ᵐ p ∂(unitPlanarPoissonLaw : Measure PlanarVagueMeasure),
      ∀ i, ∃ n : ℕ, p.measure.real (B i) = (n:ℝ) := by
  let E := {p : PlanarVagueMeasure | ∀ i, ∃ n : ℕ, p.measure.real (B i) = (n:ℝ)}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i, ⋃ n : ℕ, {p | p.measure.real (B i) = (n:ℝ)} := by ext p; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun n ↦
      (PlanarVagueMeasure.measurable_compactWindowMass (hB i)) (measurableSet_singleton (n:ℝ))
  change ∀ᵐ p ∂PlanarPoissonSample.law.map PlanarPoissonSample.configuration, p ∈ E
  apply (ae_map_iff PlanarPoissonSample.continuous_configuration.measurable.aemeasurable hE).mpr
  exact ae_of_all _ fun x i ↦ by
    obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded x
      (hB i).measurableSet (hB i).isBounded
    exact ⟨n, by change (PlanarPoissonSample.atoms x (B i)).toReal = _; rw [hn,ENNReal.toReal_natCast]⟩

theorem poissonTraceCoupledLimitLaw_frontier_windowCountEvent (r : ℝ)
    {B : I → Set ℂ} {D : J → Set ℂ} (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    (hBN : ∀ i, volume (frontier (B i)) = 0) (hDN : ∀ j, volume (frontier (D j)) = 0)
    (k : (I → ℕ) × (J → ℕ)) :
    (poissonTraceCoupledLimitLaw r : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure))
      (frontier (traceCoupledWindowCountEvent B D k)) = 0 := by
  let Q := (poissonTraceCoupledLimitLaw r : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure))
  let F (p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure) := p.2.1
  let G (p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure) := p.2.2
  let S := planarWindowCountEvent B k.1
  let T := planarWindowCountEvent D k.2
  have hF : Continuous F := continuous_snd.fst
  have hG : Continuous G := continuous_snd.snd
  have hFS : Q.map F = unitPlanarPoissonLaw :=
    congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure))
      (poissonTraceCoupledLimitLaw_map_original r)
  have hGT : Q.map G = unitPlanarPoissonLaw :=
    congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure))
      (poissonTraceCoupledLimitLaw_map_centered r)
  have hS : Q (F ⁻¹' frontier S) = 0 := by
    rw [← Measure.map_apply hF.measurable isClosed_frontier.measurableSet,hFS]
    exact unitPlanarPoissonLaw_frontier_windowCountEvent hB hBN k.1
  have hT : Q (G ⁻¹' frontier T) = 0 := by
    rw [← Measure.map_apply hG.measurable isClosed_frontier.measurableSet,hGT]
    exact unitPlanarPoissonLaw_frontier_windowCountEvent hD hDN k.2
  change Q (frontier (F ⁻¹' S ∩ G ⁻¹' T)) = 0
  apply measure_mono_null _ (measure_union_null hS hT)
  intro p hp
  rcases frontier_inter_subset _ _ hp with hp | hp
  · exact Or.inl (hF.frontier_preimage_subset _ hp.1)
  · exact Or.inr (hG.frontier_preimage_subset _ hp.2)

theorem ae_integer_traceCoupledLimitLaw_compactCounts (r : ℝ)
    {B : I → Set ℂ} {D : J → Set ℂ} (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j)) :
    ∀ᵐ p ∂(poissonTraceCoupledLimitLaw r : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      (∀ i, ∃ n : ℕ, p.2.1.measure.real (B i) = (n:ℝ)) ∧
      (∀ j, ∃ n : ℕ, p.2.2.measure.real (D j) = (n:ℝ)) := by
  let Q := (poissonTraceCoupledLimitLaw r : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure))
  let U := (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)
  have hF : MeasurePreserving (fun p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure ↦ p.2.1) Q U :=
    ⟨measurable_snd.fst, congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure))
      (poissonTraceCoupledLimitLaw_map_original r)⟩
  have hG : MeasurePreserving (fun p : ℂ × PlanarVagueMeasure × PlanarVagueMeasure ↦ p.2.2) Q U :=
    ⟨measurable_snd.snd, congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure))
      (poissonTraceCoupledLimitLaw_map_centered r)⟩
  exact (hF.quasiMeasurePreserving.ae (ae_integer_compactWindowMass_unitPlanarPoissonLaw hB)).and
    (hG.quasiMeasurePreserving.ae (ae_integer_compactWindowMass_unitPlanarPoissonLaw hD))

set_option maxHeartbeats 3100000 in
theorem tendstoUniformly_traceCoupledWindowCountLaw (P : ℕ → ProbabilityMeasure
    (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)) (r : ℝ)
    (h : Tendsto P atTop (𝓝 (poissonTraceCoupledLimitLaw r)))
    {B : I → Set ℂ} {D : J → Set ℂ} (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    (hBN : ∀ i, volume (frontier (B i)) = 0) (hDN : ∀ j, volume (frontier (D j)) = 0)
    (hInt : ∀ n, ∀ᵐ p ∂(P n : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      (∀ i, ∃ k : ℕ, p.2.1.measure.real (B i) = (k:ℝ)) ∧
      (∀ j, ∃ k : ℕ, p.2.2.measure.real (D j) = (k:ℝ))) :
    let V := traceCoupledWindowCountReadout B D
    TendstoUniformly (fun n S ↦ ((P n).map V : Measure ((I → ℕ) × (J → ℕ))).real S)
      (fun S ↦ ((poissonTraceCoupledLimitLaw r).map V : Measure ((I → ℕ) × (J → ℕ))).real S) atTop := by
  intro V
  let A (n : ℕ) := ((P n).map V : Measure ((I → ℕ) × (J → ℕ)))
  let Q := ((poissonTraceCoupledLimitLaw r).map V : Measure ((I → ℕ) × (J → ℕ)))
  apply tendstoUniformly_discreteProbability_of_singletons A Q
  intro k
  apply (ENNReal.tendsto_toReal (measure_ne_top Q {k})).comp
  have hE := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (poissonTraceCoupledLimitLaw_frontier_windowCountEvent r hB hD hBN hDN k)
  have hA (n : ℕ) : A n {k} = (P n : Measure _) (traceCoupledWindowCountEvent B D k) :=
    traceCoupledWindowCountEvent_measure_eq_singleton (P n) hB hD (hInt n) k
  have hQ : Q {k} = (poissonTraceCoupledLimitLaw r : Measure _) (traceCoupledWindowCountEvent B D k) :=
    traceCoupledWindowCountEvent_measure_eq_singleton (poissonTraceCoupledLimitLaw r) hB hD
      (ae_integer_traceCoupledLimitLaw_compactCounts r hB hD) k
  rw [hQ]
  exact hE.congr (fun n ↦ (hA n).symm)

end NHBandPoisson

