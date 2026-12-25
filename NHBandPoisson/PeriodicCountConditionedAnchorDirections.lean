module

public import NHBandPoisson.PeriodicRadialAnchorCountConditioning
public import NHBandPoisson.PeriodicRadialAnchorDirectionLimits
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! On a prescribed positive-probability spectral count event, the direction
limits still factor from the conditioned eigenvalue and spatial anchor law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem abs_cond_real_sub_le_of_eventVariation {X : Type*} [MeasurableSpace X]
    (M N : Measure X) {E B : Set X} (hE : MeasurableSet E)
    (hMass : M E = N E) {ε : ℝ} (hV : |M.real (E ∩ B) - N.real (E ∩ B)| ≤ ε) :
    |(cond M E).real B - (cond N E).real B| ≤ ε / M.real E := by
  simp only [measureReal_def] at hV ⊢
  rw [cond_apply hE, cond_apply hE, ← hMass, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    div_eq_mul_inv, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr ENNReal.toReal_nonneg)

variable {W L k m : ℕ} {Y : Type*} [MeasurableSpace Y]

local notation "Index" => Fin (Fintype.card (Site W L))

def periodicProjectedCountConditionedAnchorDirectionLaw [NeZero L] (left : Fin k → Bool) (s : ℝ)
    (z : ℂ) (r : Fin k → Index) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (C : Set (Fin m → ℕ)) {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (RadialAnchorCountGeometry k m × Y) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let hSelect i := measurable_periodicRadialRankLineIndex (left i) s z (r i)
  let : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left hSelect
  conditionedObservationLaw (familyLineAnchorLaw left select)
    ((measurable_periodicRadialAnchorCountGeometry left s z r hB).prodMk
      (hD.comp (measurable_familyAnchorCoordinateShares left hSelect)))
    (familyAnchorWindowCounts s z B ⁻¹' C)

set_option maxHeartbeats 800000 in
theorem abs_periodicProjectedCountConditionedAnchorDirectionLaw_sub_product_le [NeZero L]
    (hW : 0 < W) (hL : 4 ≤ L) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin m → ℕ))
    {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D)
    (hPos : 0 < (familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))).real
      (familyAnchorWindowCounts s z B ⁻¹' C))
    {A : Set (RadialAnchorCountGeometry k m × Y)} (hA : MeasurableSet A) :
    |(periodicProjectedCountConditionedAnchorDirectionLaw left s z r hB C hD : Measure _).real A -
      ((periodicCountConditionedRadialAnchorGeometryLaw left s z r hB C).prod
        (observationLaw (sphericalFamilyCoordinateShareLaw W k) hD) : Measure _).real A| ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure _).real (radialFamilyLocationCollision k) /
        (familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))).real
          (familyAnchorWindowCounts s z B ⁻¹' C) := by
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  have hSelect i : Measurable (select i) := measurable_periodicRadialRankLineIndex (left i) s z (r i)
  let μ := familyLineAnchorLaw left select
  have : IsProbabilityMeasure μ := isProbabilityMeasure_familyLineAnchorLaw left hSelect
  let R := periodicRadialAnchorCountGeometry left s z r B
  let S := familyAnchorCoordinateShares left select
  have hR : Measurable R := measurable_periodicRadialAnchorCountGeometry left s z r hB
  have hS : Measurable S := measurable_familyAnchorCoordinateShares left hSelect
  let P (p : FamilyAnchorInput (Fin k) W L) := (R p, D (S p))
  have hP : Measurable P := hR.prodMk (hD.comp hS)
  let ρ := sphericalFamilyCoordinateShareLaw W k
  let κ := ρ.map D
  have : IsProbabilityMeasure κ := inferInstanceAs (IsProbabilityMeasure (ρ.map D))
  let M := μ.map P
  let N := (μ.map R).prod κ
  let E : Set (RadialAnchorCountGeometry k m) := Prod.snd ⁻¹' C
  let F : Set (RadialAnchorCountGeometry k m × Y) := Prod.fst ⁻¹' E
  have hE : MeasurableSet E := measurable_snd C.to_countable.measurableSet
  have hF : MeasurableSet F := measurable_fst hE
  have hMass : M F = μ (R ⁻¹' E) := Measure.map_apply hP hF
  have hMassN : N F = μ (R ⁻¹' E) := by
    have h : MeasurePreserving Prod.fst N (μ.map R) := measurePreserving_fst
    change N (Prod.fst ⁻¹' E) = _
    rw [← Measure.map_apply measurable_fst hE, h.map_eq, Measure.map_apply hR hE]
  have hNZ : μ (R ⁻¹' E) ≠ 0 := by
    intro he
    change 0 < (μ (R ⁻¹' E)).toReal at hPos
    simp [he] at hPos
  have hM : (periodicProjectedCountConditionedAnchorDirectionLaw left s z r hB C hD : Measure _) =
      cond M F := by
    change (↑(conditionedObservationLaw μ hP (P ⁻¹' F)) : Measure (RadialAnchorCountGeometry k m × Y)) = _
    rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hP (E := P ⁻¹' F) hNZ,
      cond_map_of_measurePreserving (show MeasurePreserving P μ M from ⟨hP, rfl⟩) hF]
  have hN : ((periodicCountConditionedRadialAnchorGeometryLaw left s z r hB C).prod
        (observationLaw ρ hD) : Measure _) = cond N F := by
    change (↑(conditionedObservationLaw μ hR (R ⁻¹' E)) : Measure (RadialAnchorCountGeometry k m)).prod κ = _
    rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hR hNZ,
      cond_map_of_measurePreserving (show MeasurePreserving R μ (μ.map R) from ⟨hR, rfl⟩) hE]
    exact (cond_prod_preimage_fst (μ.map R) κ E).symm
  let T : (RadialAnchorCountGeometry k m × (Fin k → Fin W → ℝ)) → _ := Prod.map id D
  have hT : Measurable T := measurable_id.prodMap hD
  have hJ : Measurable (fun p : FamilyAnchorInput (Fin k) W L ↦ (R p, S p)) := hR.prodMk hS
  have hMapM : M = (μ.map (fun p ↦ (R p, S p))).map T :=
    (Measure.map_map hT hJ).symm
  have hMapN : N = ((μ.map R).prod ρ).map T := by
    change _ = ((μ.map R).prod ρ).map (Prod.map id D)
    rw [← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]
  rw [hM, hN, periodicSampledRadialFamilyMarkLaw_locationCollision_real]
  have hV : |M.real (F ∩ A) - N.real (F ∩ A)| ≤
      μ.real (distinctFamilyAnchors (I := Fin k) (W := W) (L := L))ᶜ := by
    rw [hMapM, hMapN, map_measureReal_apply hT (hF.inter hA), map_measureReal_apply hT (hF.inter hA)]
    exact abs_familyAnchorDirections_real_law_sub_prod_le_collision hW hL left hSelect
      (fun U i A ↦ periodicRadialRankLineIndex_unitaryBlockConjugation (left i) s z (r i) U A)
      R hR (periodicRadialAnchorCountGeometry_unitary left s z r B) (hT (hF.inter hA))
  have hDen : M.real F = μ.real (R ⁻¹' E) := congrArg ENNReal.toReal hMass
  change _ ≤ μ.real (distinctFamilyAnchors (I := Fin k) (W := W) (L := L))ᶜ / μ.real (R ⁻¹' E)
  rw [← hDen]
  exact abs_cond_real_sub_le_of_eventVariation M N hF (hMass.trans hMassN.symm) hV


set_option maxHeartbeats 1000000 in
theorem tendsto_periodicProjectedCountConditionedAnchorDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hGeometry : BulkPeriodicCountConditionedRadialAnchorGeometryLaw)
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (q : Fin k → ℕ) (hq : Injective q) (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (C : Set (Fin m → ℕ)) (hPos : 0 < MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C))
    {D : ∀ n, (Fin k → Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)) atTop (𝓝 Q)) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedCountConditionedAnchorDirectionLaw left (s n) (z n) (r n) hB C (hD n))
      atTop (𝓝 ((poissonCountConditionedRadialAnchorGeometryLaw q hB C).prod Q)) := by
  intro _ s
  let P n := periodicProjectedCountConditionedAnchorDirectionLaw left (s n) (z n) (r n) hB C (hD n)
  let H n := periodicCountConditionedRadialAnchorGeometryLaw left (s n) (z n) (r n) hB C
  let K n := observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)
  let Hlimit := poissonCountConditionedRadialAnchorGeometryLaw q hB C
  let p n := (familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) (s n) (z n) (r n i))).real
    (familyAnchorWindowCounts (s n) (z n) B ⁻¹' C)
  let plimit := MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C)
  let c n := (periodicSampledRadialFamilyMarkLaw left (s n) (z n) (r n) : Measure _).real
    (radialFamilyLocationCollision k)
  obtain ⟨hp : Tendsto p atTop (𝓝 plimit), hH : Tendsto H atTop (𝓝 Hlimit)⟩ :=
    hGeometry δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left m B hB hBb C hPos
  have hc : Tendsto c atTop (𝓝 0) :=
    tendsto_zero_radialFamilyLocationCollision_of_weak hq
      (hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left)
  have hRatio : Tendsto (fun n ↦ c n / p n) atTop (𝓝 0) := by
    change Tendsto (c / p) atTop (𝓝 0)
    simpa only [zero_div] using hc.div hp hPos.ne'
  have hProd : Tendsto (fun n ↦ (H n).prod (K n)) atTop (𝓝 (Hlimit.prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hQ)
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation P _ _ hProd
  intro ε hε
  filter_upwards [hp.eventually (lt_mem_nhds hPos), hRatio.eventually (gt_mem_nhds hε)] with n hn hSmall
  intro A hA
  exact (abs_periodicProjectedCountConditionedAnchorDirectionLaw_sub_product_le (hW n) (hL n)
    left (s n) (z n) (r n) hB C (hD n) hn hA).trans_lt hSmall

def BulkPeriodicCountConditionedConstantWidthAnchorDirectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W : ℕ) (L : ℕ → ℕ), 1 ≤ W → ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio W (W * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site W (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (left : Fin k → Bool)
        (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)),
          (∀ i, Bornology.IsBounded (B i)) → ∀ C : Set (Fin m → ℕ),
          0 < MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C) →
            let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
            let s n := Real.sqrt (((W * L n : ℕ) : ℝ) * bulkMeanDensityLimit W (z n))
            Tendsto (fun n ↦ periodicProjectedCountConditionedAnchorDirectionLaw left (s n) (z n) (r n)
              hB C (measurable_id : Measurable (id : (Fin k → Fin W → ℝ) → _))) atTop
              (𝓝 ((poissonCountConditionedRadialAnchorGeometryLaw q hB C).prod
                (observationLaw (sphericalFamilyCoordinateShareLaw W k) measurable_id)))

theorem bulkPeriodicCountConditionedConstantWidthAnchorDirectionLaw_of_geometry
    (hGeometry : BulkPeriodicCountConditionedRadialAnchorGeometryLaw)
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) : BulkPeriodicCountConditionedConstantWidthAnchorDirectionLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left m B hB hBb C hPos
  exact tendsto_periodicProjectedCountConditionedAnchorDirectionLaw hGeometry hWeak hδ hδ'
    (fun _ ↦ W) L (fun _ ↦ hW) hL hN hScale z hz q hq r hr left hB hBb C hPos
    (D := fun _ ↦ id) (fun _ ↦ measurable_id) tendsto_const_nhds

def BulkPeriodicCountConditionedGrowingWidthAnchorCoordinateLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k d : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (left : Fin k → Bool)
        (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)),
          (∀ i, Bornology.IsBounded (B i)) → ∀ C : Set (Fin m → ℕ),
          0 < MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C) →
            let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦ periodicProjectedCountConditionedAnchorDirectionLaw left (s n) (z n) (r n)
              hB C (measurable_scaledLeadingCoordinateShares (W n) k d)) atTop
              (𝓝 ((poissonCountConditionedRadialAnchorGeometryLaw q hB C).prod (independentUnitExpFamilyLaw k d)))

theorem bulkPeriodicCountConditionedGrowingWidthAnchorCoordinateLaw_of_geometry
    (hGeometry : BulkPeriodicCountConditionedRadialAnchorGeometryLaw)
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) : BulkPeriodicCountConditionedGrowingWidthAnchorCoordinateLaw := by
  intro δ hδ hδ' W L hW hL hGrow hN hScale z hz k d q hq r hr left m B hB hBb C hPos
  exact tendsto_periodicProjectedCountConditionedAnchorDirectionLaw hGeometry hWeak hδ hδ'
    W L hW hL hN hScale z hz q hq r hr left hB hBb C hPos
    (fun n ↦ measurable_scaledLeadingCoordinateShares (W n) k d)
    (tendsto_sphericalFamilyScaledLeadingCoordinateShareLaw W hGrow k d)

end NHBandPoisson
