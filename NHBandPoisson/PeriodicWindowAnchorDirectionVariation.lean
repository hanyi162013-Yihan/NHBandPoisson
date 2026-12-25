module

public import NHBandPoisson.PeriodicAnchorDirectionPointProcess
public import NHBandPoisson.FiniteSpectralWindowAtoms
public import NHBandPoisson.PeriodicOrderedAnchorCountDirectionLaw

/-! In a bounded spectral window, the whole direction-marked configuration
is close in variation to independent directions on the exact finite geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

theorem abs_map_real_sub_le_of_eq_outside {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F G : Ω → X} (hF : Measurable F) (hG : Measurable G)
    {E : Set Ω} (hEq : ∀ x ∉ E, F x = G x) {C : Set X} (hC : MeasurableSet C) :
    |(μ.map F).real C - (μ.map G).real C| ≤ μ.real E := by
  rw [map_measureReal_apply hF hC, map_measureReal_apply hG hC]
  refine (abs_measureReal_sub_le_measureReal_symmDiff (hF hC).nullMeasurableSet
    (hG hC).nullMeasurableSet).trans (measureReal_mono ?_)
  intro x hx
  by_contra hn
  simp [Set.mem_symmDiff, hEq x hn] at hx

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]

abbrev RawAnchorDirectionPoint := AnchorDirectionPoint (Fin W → ℝ)

abbrev RawAnchorDirectionProcess := AnchorDirectionPointProcess (Fin W → ℝ)

def windowAnchorDirectionReadout (left : Bool) (B : Set ℂ) (m : ℕ)
    (p : SampledAnchorProfileJointObservation × (ℕ → Fin W → ℝ)) : RawAnchorDirectionProcess (W := W) :=
  finiteSpectralWindowAtoms anchorDirectionSpectrum B m (anchorDirectionPoints left p)

theorem measurable_windowAnchorDirectionReadout (left : Bool) {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (windowAnchorDirectionReadout (W := W) left B m) :=
  (measurable_finiteSpectralWindowAtoms continuous_anchorDirectionSpectrum.measurable hB m).comp
    (continuous_anchorDirectionPoints left).measurable

def periodicWindowAnchorDirectionLaw (left : Bool) (s : ℝ) (z : ℂ) (B : Set ℂ) :
    ProbabilityMeasure (RawAnchorDirectionProcess (W := W)) :=
  (periodicProjectedOrderedAnchorDirectionLaw (L := L) (fun _ ↦ left) s z
    (measurable_id : Measurable (id : (Fin W → ℝ) → _))).map
      (windowAnchorDirectionReadout left B (Fintype.card (Site W L)))

def periodicIndependentWindowAnchorDirectionLaw (left : Bool) (s : ℝ) (z : ℂ) (B : Set ℂ) :
    ProbabilityMeasure (RawAnchorDirectionProcess (W := W)) :=
  ((observationLaw (fullOrientedLineAnchorLaw W L) (measurable_periodicSampledAnchorProfileJointObservation s z)).prod
    (iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W))).map
      (windowAnchorDirectionReadout left B (Fintype.card (Site W L)))

def periodicWindowAnchorTailEvent (left : Bool) (s : ℝ) (z : ℂ) (k : ℕ) (R : ℝ) :
    Set (FullAnchorInput W L) :=
  {p | ‖(periodicNearestMarkedPoint false left s z p.1
    (rankIndexWithFallback (Fintype.card (Site W L)) k).val).1‖ ≤ R}

theorem measurableSet_periodicWindowAnchorTailEvent (left : Bool) (s : ℝ) (z : ℂ) (k : ℕ) (R : ℝ) :
    MeasurableSet (periodicWindowAnchorTailEvent (W := W) (L := L) left s z k R) :=
  measurableSet_le
    ((measurable_fst.comp ((measurable_periodicNearestMarkedPoint false left s z
      (rankIndexWithFallback (Fintype.card (Site W L)) k).val).comp measurable_fst)).norm) measurable_const

theorem windowAnchorDirectionReadout_periodic_eq_prefix {B : Set ℂ} {R : ℝ}
    (hBR : B ⊆ closedBall (0 : ℂ) R) (left : Bool) (s : ℝ) (z : ℂ) {k : ℕ}
    (hk : k < Fintype.card (Site W L)) (p : FullAnchorInput W L)
    (hOut : p ∉ periodicWindowAnchorTailEvent left s z k R) (u : ℕ → Fin W → ℝ) :
    windowAnchorDirectionReadout left B (Fintype.card (Site W L)) (periodicSampledAnchorProfileJointObservation s z p, u) =
      windowAnchorDirectionReadout left B k (periodicSampledAnchorProfileJointObservation s z p, u) := by
  apply finiteSpectralWindowAtoms_of_prefix hk.le
  intro j hkj hj hIn
  have hNorm : ‖(periodicNearestMarkedPoint false left s z p.1
      (rankIndexWithFallback (Fintype.card (Site W L)) j).val).1‖ ≤ R := by
    have h := hBR hIn
    rw [mem_closedBall, dist_zero_right] at h
    exact h
  have hMono := monotone_periodicNearestMarkedPoint_norm left s z p.1
    (show (rankIndexWithFallback (Fintype.card (Site W L)) k).val ≤
        (rankIndexWithFallback (Fintype.card (Site W L)) j).val by
      rw [rankIndexWithFallback_val_eq hk, rankIndexWithFallback_val_eq hj]
      exact hkj)
  exact hOut (hMono.trans hNorm)

def fillAnchorDirectionPrefix (k : ℕ) (u : Fin k → Fin W → ℝ) (j : ℕ) : Fin W → ℝ :=
  if h : j < k then u ⟨j, h⟩ else 0

theorem measurable_fillAnchorDirectionPrefix (k : ℕ) :
    Measurable (fillAnchorDirectionPrefix (W := W) k) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j < k
  · simpa only [fillAnchorDirectionPrefix, dite_eq_left h] using
      (measurable_pi_apply (⟨j, h⟩ : Fin k) : Measurable (fun u : Fin k → Fin W → ℝ ↦ u ⟨j, h⟩))
  · simp only [fillAnchorDirectionPrefix, dite_eq_right h]
    exact measurable_const

set_option maxHeartbeats 1600000 in
theorem abs_periodicWindowAnchorDirectionLaw_sub_independent_le
    (hW : 0 < W) (hL : 4 ≤ L) (left : Bool) (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) {R : ℝ} (hBR : B ⊆ closedBall (0 : ℂ) R)
    {k : ℕ} (hk : k < Fintype.card (Site W L)) {C : Set (RawAnchorDirectionProcess (W := W))}
    (hC : MeasurableSet C) :
    |(periodicWindowAnchorDirectionLaw (W := W) (L := L) left s z B).toMeasure.real C -
      (periodicIndependentWindowAnchorDirectionLaw (W := W) (L := L) left s z B).toMeasure.real C| ≤
      2 * (fullOrientedLineAnchorLaw W L).real (periodicWindowAnchorTailEvent left s z k R) +
      (periodicSampledRadialFamilyMarkLaw (fun _ : Fin k ↦ left) s z
        (fun j ↦ rankIndexWithFallback (Fintype.card (Site W L)) j.val) : Measure (RadialFamilyMarks k)).real (radialFamilyLocationCollision k) := by
  let μ := fullOrientedLineAnchorLaw W L
  let T := periodicWindowAnchorTailEvent (W := W) (L := L) left s z k R
  let H := observationLaw μ (measurable_periodicSampledAnchorProfileJointObservation s z)
  let κ := iidOrderedAnchorDirectionLaw (sphericalSingleAnchorDirectionLaw W)
  let P := periodicProjectedOrderedAnchorDirectionLaw (L := L) (fun _ ↦ left) s z
    (measurable_id : Measurable (id : (Fin W → ℝ) → _))
  let Q := H.prod κ
  let U n := windowAnchorDirectionReadout (W := W) left B n
  let hU n := measurable_windowAnchorDirectionReadout (W := W) left hB n
  let N := Fintype.card (Site W L)
  let A := periodicOrderedAnchorDirectionObservation (W := W) (L := L) left s z (id : (Fin W → ℝ) → _)
  let G := Prod.map (periodicSampledAnchorProfileJointObservation (W := W) (L := L) s z) (id : (ℕ → Fin W → ℝ) → _)
  have hA : Measurable A := measurable_periodicOrderedAnchorDirectionObservation left s z measurable_id
  have hG : Measurable G := (measurable_periodicSampledAnchorProfileJointObservation s z).prodMap measurable_id
  have hPG : (P : Measure (SampledAnchorProfileJointObservation × (ℕ → Fin W → ℝ))) = μ.map A := rfl
  have hQG : (Q : Measure (SampledAnchorProfileJointObservation × (ℕ → Fin W → ℝ))) =
      (μ.prod (κ : Measure (ℕ → Fin W → ℝ))).map G := by
    change _ = (μ.prod (κ : Measure (ℕ → Fin W → ℝ))).map
      (Prod.map (periodicSampledAnchorProfileJointObservation s z) id)
    rw [← Measure.map_prod_map _ _ (measurable_periodicSampledAnchorProfileJointObservation s z) measurable_id,
      Measure.map_id]
    rfl
  have hP : |(↑(P.map (U N)) : Measure (RawAnchorDirectionProcess (W := W))).real C -
      (↑(P.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C| ≤ μ.real T := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hPG,
      Measure.map_map (hU N) hA, Measure.map_map (hU k) hA]
    exact abs_map_real_sub_le_of_eq_outside μ ((hU N).comp hA) ((hU k).comp hA)
      (fun p hp ↦ windowAnchorDirectionReadout_periodic_eq_prefix hBR left s z hk p hp _) hC
  have hQ : |(↑(Q.map (U N)) : Measure (RawAnchorDirectionProcess (W := W))).real C -
      (↑(Q.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C| ≤ μ.real T := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hQG,
      Measure.map_map (hU N) hG, Measure.map_map (hU k) hG]
    have hEvent : MeasurableSet T := measurableSet_periodicWindowAnchorTailEvent left s z k R
    have hM : MeasurePreserving Prod.fst (μ.prod (κ : Measure (ℕ → Fin W → ℝ))) μ := measurePreserving_fst
    have hMass : (μ.prod (κ : Measure (ℕ → Fin W → ℝ))).real (Prod.fst ⁻¹' T) = μ.real T := by
      rw [← map_measureReal_apply measurable_fst hEvent, hM.map_eq]
    rw [← hMass]
    exact abs_map_real_sub_le_of_eq_outside _ ((hU N).comp hG) ((hU k).comp hG)
      (fun p hp ↦ windowAnchorDirectionReadout_periodic_eq_prefix hBR left s z hk p.1 hp p.2) hC
  let J (o : SampledAnchorProfileJointObservation × (Fin k → Fin W → ℝ)) :=
    U k (o.1, fillAnchorDirectionPrefix k o.2)
  have hJ : Measurable J := (hU k).comp
    (measurable_fst.prodMk ((measurable_fillAnchorDirectionPrefix k).comp measurable_snd))
  have hCut : U k = J ∘ readOrderedPrefix k := by
    funext o
    apply finiteSpectralWindowAtoms_congr_prefix
    intro j hj
    change (o.1.1 j left, o.2 j) = (o.1.1 j left, fillAnchorDirectionPrefix k (fun i ↦ o.2 i.val) j)
    rw [fillAnchorDirectionPrefix, dite_eq_left hj]
  have hMP : (P.map (U k)) = (P.map (readOrderedPrefix k)).map J := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hJ (continuous_readOrderedPrefix k).measurable, hCut]
  have hMQ : (Q.map (U k)) = (Q.map (readOrderedPrefix k)).map J := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hJ (continuous_readOrderedPrefix k).measurable, hCut]
  let r (j : Fin k) := rankIndexWithFallback (Fintype.card (Site W L)) j.val
  have hInj : Injective (fun j : Fin k ↦ (left, r j)) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun p : Bool × Fin N ↦ p.2.val) hij
    change (rankIndexWithFallback N i.val).val = (rankIndexWithFallback N j.val).val at h
    rw [rankIndexWithFallback_val_eq (i.isLt.trans hk), rankIndexWithFallback_val_eq (j.isLt.trans hk)] at h
    exact h
  have hMiddle : |(↑(P.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C -
      (↑(Q.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C| ≤
      (periodicSampledRadialFamilyMarkLaw (fun _ : Fin k ↦ left) s z r : Measure _).real
        (radialFamilyLocationCollision k) := by
    have hPush (M : ProbabilityMeasure (SampledAnchorProfileJointObservation × (Fin k → Fin W → ℝ))) :
        (M.map J).toMeasure.real C = M.toMeasure.real (J ⁻¹' C) :=
      map_measureReal_apply hJ hC
    rw [hMP, hMQ, hPush, hPush]
    have hPreP := map_periodicProjectedOrderedAnchorDirectionLaw_prefix (W := W) (L := L)
      (fun _ ↦ left) s z k (measurable_id : Measurable (id : (Fin W → ℝ) → _))
    have hPreQ := map_prod_iidOrderedAnchorDirectionLaw_prefix k H (sphericalSingleAnchorDirectionLaw W)
    rw [show P.map (readOrderedPrefix k) = _ from hPreP, show Q.map (readOrderedPrefix k) = _ from hPreQ]
    have hRef : iidAnchorDirectionPrefixLaw k (sphericalSingleAnchorDirectionLaw W) =
        observationLaw (sphericalFamilyCoordinateShareLaw W k)
          (measurable_id : Measurable (id : (Fin k → Fin W → ℝ) → _)) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id.symm
    rw [hRef]
    exact abs_periodicProjectedFullAnchorDirectionLaw_sub_product_le hW hL (fun _ ↦ left) s z r
      hInj (measurable_id : Measurable (id : (Fin k → Fin W → ℝ) → _)) (hJ hC)
  change |(↑(P.map (U N)) : Measure (RawAnchorDirectionProcess (W := W))).real C -
    (↑(Q.map (U N)) : Measure (RawAnchorDirectionProcess (W := W))).real C| ≤ _
  exact (abs_sub_le _ ((↑(P.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C) _).trans
    (by
      have hT := abs_sub_le
        ((↑(P.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C)
        ((↑(Q.map (U k)) : Measure (RawAnchorDirectionProcess (W := W))).real C)
        ((↑(Q.map (U N)) : Measure (RawAnchorDirectionProcess (W := W))).real C)
      calc
        _ ≤ μ.real T + ((periodicSampledRadialFamilyMarkLaw (fun _ : Fin k ↦ left) s z r : Measure _).real
            (radialFamilyLocationCollision k) + μ.real T) :=
          add_le_add hP (hT.trans (add_le_add hMiddle (by rwa [abs_sub_comm])))
        _ = _ := by ring)

end NHBandPoisson
