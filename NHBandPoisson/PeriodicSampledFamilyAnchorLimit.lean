module

public import NHBandPoisson.PeriodicRadialFamilyBarycenters
public import NHBandPoisson.PeriodicFamilyCenteredLaw
public import NHBandPoisson.PeriodicMaximizerBarycenterAgreement
public import NHBandPoisson.ObservationPairWithConstantLimit

/-! The joint family of uniformly sampled maximizing blocks has
the same Poisson location limit as the corresponding barycenters. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ}

def periodicSampledRadialFamilyMarks (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) (p : BandMatrix W L × (Fin k → Fin L)) :
    RadialFamilyMarks k :=
  fun i ↦ ((periodicRadialFamilyBarycenters left s z r p.1 i).1, blockCoordinate (p.2 i))

theorem measurable_periodicSampledRadialFamilyMarks (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) : Measurable (periodicSampledRadialFamilyMarks left s z r) := by
  apply Measurable.of_eval
  intro i
  have hF : Measurable (fun p : BandMatrix W L × (Fin k → Fin L) ↦
      (periodicRadialFamilyBarycenters left s z r p.1 i).1) :=
    measurable_fst.comp ((measurable_periodicNearestMarkedPoint false (left i) s z (r i).val).comp measurable_fst)
  have hB : Measurable (fun p : BandMatrix W L × (Fin k → Fin L) ↦ blockCoordinate (p.2 i)) :=
    (Measurable.of_discrete : Measurable (blockCoordinate (L := L))).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact hF.prodMk hB

theorem abs_sampledBlockCoordinate_sub_nearestBarycenter_le {A : BandMatrix W L}
    (left : Bool) (s : ℝ) (z : ℂ) (r : Fin (Fintype.card (Site W L))) (c : Fin L)
    {U : Set ℂ} {ε : ℝ}
    (hLoc : periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s : ℂ) * (w - z)) ⁻¹' U) ε A)
    (hNear : (periodicNearestMarkedPoint false left s z A r.val).1 ∈ U)
    {v : BandVector W L} (hv : totalMass v = 1)
    (hE : RightEigenpair (if left then Aᴴ else A)
      (orderedEigenvalues (if left then Aᴴ else A) (periodicRadialRankLineIndex left s z r A)) v)
    (hP : orderedRightLine (if left then Aᴴ else A) (periodicRadialRankLineIndex left s z r A) = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) c) :
    |blockCoordinate c - (periodicNearestMarkedPoint false left s z A r.val).2| ≤ ε := by
  rw [periodicNearestBarycenterPoint_eq_selectedIndex] at hNear ⊢
  cases left
  · let j := periodicRadialRankLineIndex false s z r A
    change orderedRightLine A j = lineProjector v at hP
    change |blockCoordinate c - orderedRightLineBlockBarycenter A j| ≤ ε
    rw [orderedRightLineBlockBarycenter_lineProjector hP]
    exact hLoc _ hNear v hv (Or.inl hE) c hMax
  · let j := periodicRadialRankLineIndex true s z r A
    let w := conj (orderedEigenvalues Aᴴ j)
    change RightEigenpair Aᴴ (orderedEigenvalues Aᴴ j) v at hE
    have hLeft : LeftEigenpair A w v := by
      simpa only [w, LeftEigenpair, Complex.conjCLE_apply, starRingEnd_apply, star_star] using hE
    change orderedRightLine Aᴴ j = lineProjector v at hP
    change |blockCoordinate c - orderedRightLineBlockBarycenter Aᴴ j| ≤ ε
    rw [orderedRightLineBlockBarycenter_lineProjector hP]
    exact hLoc w hNear v hv (Or.inr hLeft) c hMax

variable [NeZero L]

def periodicSampledRadialFamilyMarkLaw (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) : ProbabilityMeasure (RadialFamilyMarks k) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
  observationLaw (familyLineAnchorLaw left select) (measurable_periodicSampledRadialFamilyMarks left s z r)

omit [NeZero L] in
def BulkPeriodicSampledRadialFamilyMarkLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ),
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ periodicSampledRadialFamilyMarkLaw left (s n) (z n) (r n)) atTop
            (𝓝 (poissonRadialFamilyMarkLaw q))

set_option maxHeartbeats 1000000 in
omit [NeZero L] in
theorem bulkPeriodicSampledRadialFamilyMarkLaw_of_agreement_and_nearestLaw
    (hLoc : BulkPeriodicEigenvectorMaximizersAgree) (hWeak : BulkPeriodicNearestMarkedLaw) :
    BulkPeriodicSampledRadialFamilyMarkLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q r hr left
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let select n i := periodicRadialRankLineIndex (left i) (s n) (z n) (r n i)
  have hSelect n i : Measurable (select n i) := measurable_periodicRadialRankLineIndex (left i) _ _ _
  let μ n := familyLineAnchorLaw left (select n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_familyLineAnchorLaw left (hSelect n)
  let B n := periodicRadialFamilyBarycenters left (s n) (z n) (r n)
  let F n (p : BandMatrix (W n) (L n) × (Fin k → Fin (L n))) := B n p.1
  let E n (p : BandMatrix (W n) (L n) × (Fin k → Fin (L n))) (i : Fin k) :=
    blockCoordinate (p.2 i) - (F n p i).2
  have hB n : Measurable (B n) := measurable_periodicRadialFamilyBarycenters left _ _ _
  have hF n : Measurable (F n) := (hB n).comp measurable_fst
  have hE n : Measurable (E n) :=
    Measurable.of_eval fun i ↦
      ((Measurable.of_discrete : Measurable (blockCoordinate (L := L n))).comp
        ((measurable_pi_apply i).comp measurable_snd)).sub (measurable_snd.comp ((hF n).eval (a := i)))
  have hMatrix n : (μ n).map Prod.fst = matrixLaw (W n) (L n) :=
    map_fst_familyLineAnchorLaw left (hSelect n)
  have hFMap n : observationLaw (μ n) (hF n) = observationLaw (matrixLaw (W n) (L n)) (hB n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (B n ∘ Prod.fst) = _
    rw [← Measure.map_map (hB n) measurable_fst, hMatrix n]
    rfl
  have hBase := tendsto_periodicRadialFamilyBarycenterLaw hWeak δ hδ hδ' W L hW hL hN hScale z hz q r hr left
  have hFWeak : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 (poissonRadialFamilyMarkLaw q)) := by
    simp_rw [hFMap]
    exact hBase
  have hErr : ∀ d > 0, Tendsto (fun n ↦ (μ n).real {p | d < dist (E n p) (0 : Fin k → ℝ)}) atTop (𝓝 0) := by
    intro d hd
    apply tendsto_order.mpr
    refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_real_radialFamilyOutside_lt _ _ hFWeak (half_pos hε)
    let D n := {A : BandMatrix (W n) (L n) |
      ¬ periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' ball 0 R) d A}
    have hLocT := hLoc δ hδ hδ' W L hW hL hN hScale z hz (ball (0 : ℂ) R)
      measurableSet_ball isBounded_ball d hd
    filter_upwards [hR, (tendsto_order.mp hLocT).2 (ε / 2) (half_pos hε)] with n hOut hBad
    let T := (F n) ⁻¹' (radialFamilyOutside (k := k) R)
    let U : Set (BandMatrix (W n) (L n) × (Fin k → Fin (L n))) := Prod.fst ⁻¹' D n
    have hT : (μ n).real T < ε / 2 := by
      change ((μ n).map (F n)).real (radialFamilyOutside (k := k) R) < ε / 2 at hOut
      rw [map_measureReal_apply (hF n) (isClosed_radialFamilyOutside R).measurableSet] at hOut
      exact hOut
    have hU : (μ n).real U < ε / 2 := by
      have hMap := Measure.le_map_apply (μ := μ n) measurable_fst.aemeasurable (D n)
      rw [hMatrix n] at hMap
      exact (ENNReal.toReal_mono (measure_ne_top _ _) hMap).trans_lt hBad
    have hSubset : ∀ᵐ p ∂μ n, p ∈ {p | d < dist (E n p) 0} → p ∈ T ∪ U := by
      filter_upwards [ae_familyLineAnchorLaw_actualEigenlines (hW n) left (hSelect n)] with p hp hFar
      by_contra hNot
      have hIn (i : Fin k) : (F n p i).1 ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right]
        exact lt_of_not_ge (fun hi ↦ hNot (Or.inl ⟨i, hi⟩))
      have hGood : periodicEigenvectorMaximizersAgree
          ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' ball 0 R) d p.1 :=
        not_not.mp (fun hn ↦ hNot (Or.inr hn))
      have hBound : dist (E n p) (0 : Fin k → ℝ) ≤ d := by
        apply (dist_pi_le_iff hd.le).mpr
        intro i
        obtain ⟨v, hv, hPair, hP, hMax⟩ := hp i
        change dist (blockCoordinate (p.2 i) - (F n p i).2) 0 ≤ d
        rw [Real.dist_eq, sub_zero]
        exact abs_sampledBlockCoordinate_sub_nearestBarycenter_le (left i) (s n) (z n) (r n i) (p.2 i)
          hGood (hIn i) hv hPair hP hMax
      exact (not_lt_of_ge hBound) hFar
    calc
      _ ≤ (μ n).real (T ∪ U) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
      _ ≤ (μ n).real T + (μ n).real U := measureReal_union_le _ _
      _ < _ := by linarith only [hT, hU]
  have hPair := tendsto_pairObservationLaw_of_constant_second μ hF hE (poissonRadialFamilyMarkLaw q)
    (0 : Fin k → ℝ) hFWeak hErr
  let G (p : RadialFamilyMarks k × (Fin k → ℝ)) : RadialFamilyMarks k :=
    fun i ↦ ((p.1 i).1, (p.1 i).2 + p.2 i)
  have hG : Continuous G := continuous_pi fun i ↦
    (continuous_fst.comp ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_snd.comp ((continuous_apply i).comp continuous_fst)).add ((continuous_apply i).comp continuous_snd))
  have hT := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hG
  have hZ : ((poissonRadialFamilyMarkLaw q).map (fun x ↦ (x, (0 : Fin k → ℝ)))).map G =
      poissonRadialFamilyMarkLaw q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((poissonRadialFamilyMarkLaw q : ProbabilityMeasure _).toMeasure.map
      (fun x ↦ (x, (0 : Fin k → ℝ)))).map G) = _
    have hZero : Measurable (fun x : RadialFamilyMarks k ↦ (x, (0 : Fin k → ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map hG.measurable hZero,
      show G ∘ (fun x ↦ (x, (0 : Fin k → ℝ))) = id by funext x i; simp [G], Measure.map_id]
  rw [hZ] at hT
  apply hT.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ n).map (fun p ↦ (F n p, E n p))).map G) = _
  rw [Measure.map_map hG.measurable ((hF n).prodMk (hE n))]
  congr 1
  funext p i
  change ((F n p i).1, (F n p i).2 + (blockCoordinate (p.2 i) - (F n p i).2)) =
    ((F n p i).1, blockCoordinate (p.2 i))
  rw [add_sub_cancel]

end NHBandPoisson
