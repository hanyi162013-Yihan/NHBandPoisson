module

public import NHBandPoisson.PeriodicCircleRelativeAnchorVague
public import NHBandPoisson.PeriodicRankFamilyAnchorLaw
public import NHBandPoisson.PeriodicSampledAnchorRankProduct

/-! Centering the finite matrix at a sampled reference anchor
separates its original position from the whole relative observation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {W L : ℕ} [NeZero L]

theorem coe_blockCoordinate_add (a b : Fin L) :
    ((blockCoordinate (a + b) : ℝ) : UnitAddCircle) =
      (blockCoordinate a : UnitAddCircle) + (blockCoordinate b : UnitAddCircle) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hR : blockCoordinate a + blockCoordinate b = (a.val + b.val : ℝ) / L := by
    rw [blockCoordinate, blockCoordinate, add_div]
  rw [← AddCircle.coe_add, hR, blockCoordinate, Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_add, sub_div, div_self hL]
    have hP : ((a.val + b.val : ℝ) / L - 1) + 1 = (a.val + b.val : ℝ) / L := sub_add_cancel _ _
    rw [← hP, AddCircle.coe_add_period]
    abel_nf
  · rw [Nat.cast_add]

theorem coe_blockCoordinate_sub (a b : Fin L) :
    ((blockCoordinate (a - b) : ℝ) : UnitAddCircle) =
      (↑(blockCoordinate a - blockCoordinate b) : UnitAddCircle) := by
  rw [AddCircle.coe_sub, eq_sub_iff_add_eq, ← coe_blockCoordinate_add, sub_add_cancel]

theorem rotateRingBlocks_rotateRingBlocks (a b : Fin L) (A : BandMatrix W L) :
    rotateRingBlocks a (rotateRingBlocks b A) = rotateRingBlocks (a + b) A := by
  ext i j
  change A (ringBlockRotation W b (ringBlockRotation W a i))
    (ringBlockRotation W b (ringBlockRotation W a j)) =
      A (ringBlockRotation W (a + b) i) (ringBlockRotation W (a + b) j)
  have h (k : Site W L) : ringBlockRotation W b (ringBlockRotation W a k) =
      ringBlockRotation W (a + b) k := Prod.ext (add_assoc _ _ _) rfl
  rw [h, h]

local notation "Index" => Fin (Fintype.card (Site W L))

abbrev ReferenceCenteredAnchorInput (i₀ : OrientedLineLabels W L) :=
  BandMatrix W L × RelativeRingAnchors (OrientedLineLabels W L) L i₀

def referenceCenteredRankPoint {i₀ : OrientedLineLabels W L} (s : ℝ) (z : ℂ)
    (p : ReferenceCenteredAnchorInput i₀) (i : OrientedLineLabels W L) : CircleRelativeAnchorPoint :=
  let a := p.2.val i
  (i.1, unfoldedPeriodicRank i.1 s z i.2 p.1,
    periodicSelectedCircleProfileMark i.1 (periodicRadialRankLineIndex i.1 s z i.2)
      (rotateRingBlocks a p.1), (blockCoordinate a : UnitAddCircle))

theorem measurable_referenceCenteredRankPoint {i₀ : OrientedLineLabels W L} (s : ℝ) (z : ℂ)
    (i : OrientedLineLabels W L) :
    Measurable (fun p : ReferenceCenteredAnchorInput i₀ ↦ referenceCenteredRankPoint s z p i) := by
  have hA : Measurable (fun p : ReferenceCenteredAnchorInput i₀ ↦ p.2.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  have hR : Measurable (fun p : ReferenceCenteredAnchorInput i₀ ↦ rotateRingBlocks (p.2.val i) p.1) :=
    (measurable_fst.comp measurable_centerAtRingAnchor).comp (measurable_fst.prodMk hA)
  have hP := measurable_periodicSelectedCircleProfileMark i.1 (measurable_periodicRadialRankLineIndex i.1 s z i.2)
  have hC : Measurable (fun a : Fin L ↦ (blockCoordinate a : UnitAddCircle)) := Measurable.of_discrete
  exact measurable_const.prodMk (((measurable_unfoldedPeriodicRank i.1 s z i.2).comp measurable_fst).prodMk
    ((hP.comp hR).prodMk (hC.comp hA)))

def referenceCenteredAnchorConfiguration {i₀ : OrientedLineLabels W L} (s : ℝ) (z : ℂ)
    (p : ReferenceCenteredAnchorInput i₀) : CircleRelativeAnchorVagueObservation :=
  finite (FiniteBorelObservation.ofAtoms Finset.univ (referenceCenteredRankPoint s z p))

theorem measurable_referenceCenteredAnchorConfiguration {i₀ : OrientedLineLabels W L} (s : ℝ) (z : ℂ) :
    Measurable (referenceCenteredAnchorConfiguration (i₀ := i₀) s z) :=
  (continuous_finite_ofAtoms Finset.univ).measurable.comp
    (Measurable.of_eval (measurable_referenceCenteredRankPoint s z))

theorem referenceCenteredRankPoint_eq {i₀ : OrientedLineLabels W L} (s : ℝ) (z : ℂ)
    (p : FullAnchorInput W L) (i : OrientedLineLabels W L) :
    referenceCenteredRankPoint s z (centerAtFamilyReference i₀ (readRankedAnchorAssignment s z p)).1 i =
      circleRelativeAnchorPoint (attachAnchorDisplacement ((fullSampledRankObservation i₀.1 s z i₀.2 p).1.2,
        i.1, fullSampledRankObservation i.1 s z i.2 p)) := by
  let f (i : OrientedLineLabels W L) := (readRankedAnchorAssignment s z p).2 i
  let a := f i
  let t := f i₀
  change (i.1, unfoldedPeriodicRank i.1 s z i.2 (rotateRingBlocks t p.1),
    periodicSelectedCircleProfileMark i.1 (periodicRadialRankLineIndex i.1 s z i.2)
      (rotateRingBlocks (a - t) (rotateRingBlocks t p.1)), (blockCoordinate (a - t) : UnitAddCircle)) =
    (i.1, unfoldedPeriodicRank i.1 s z i.2 p.1,
      periodicSelectedCircleProfileMark i.1 (periodicRadialRankLineIndex i.1 s z i.2)
        (rotateRingBlocks a p.1), (↑(blockCoordinate a - blockCoordinate t) : UnitAddCircle))
  rw [unfoldedPeriodicRank_rotateRingBlocks, rotateRingBlocks_rotateRingBlocks, sub_add_cancel, coe_blockCoordinate_sub]

theorem periodicCircleRelativeAnchorConfiguration_eq [NeZero (Fintype.card (Site W L))]
    (i₀ : OrientedLineLabels W L) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    (circleRelativeAnchorJointObservation i₀.2.val i₀.1 (periodicSampledAnchorProfileJointObservation s z p)).2 =
      referenceCenteredAnchorConfiguration s z (centerAtFamilyReference i₀ (readRankedAnchorAssignment s z p)).1 := by
  apply ext_measure
  change (circleRelativeAnchorVagueObservation (relativeSampledAnchorJointObservation i₀.2.val i₀.1
    (periodicSampledAnchorProfileJointObservation s z p)).2).measure = _
  rw [periodicCircleRelativeAnchorVague_measure_eq_sum]
  have hR : rankIndexWithFallback (Fintype.card (Site W L)) i₀.2.val = i₀.2 :=
    Fin.ext (rankIndexWithFallback_val_eq i₀.2.isLt)
  change (∑ i : OrientedLineLabels W L, Measure.dirac
    (circleRelativeAnchorPoint (attachAnchorDisplacement
      ((fullSampledRankObservation i₀.1 s z (rankIndexWithFallback _ i₀.2.val) p).1.2,
        i.1, fullSampledRankObservation i.1 s z i.2 p)))) =
    ∑ i : OrientedLineLabels W L, Measure.dirac
      (referenceCenteredRankPoint s z (centerAtFamilyReference i₀ (readRankedAnchorAssignment s z p)).1 i)
  rw [hR]
  simp_rw [referenceCenteredRankPoint_eq]

theorem map_fullOrientedLineAnchorLaw_circleRelativeReferenceProduct [NeZero (Fintype.card (Site W L))]
    (i₀ : OrientedLineLabels W L) (s : ℝ) (z : ℂ) :
    (fullOrientedLineAnchorLaw W L).map (fun p ↦ ((fullSampledRankObservation i₀.1 s z i₀.2 p).1.2,
      (circleRelativeAnchorJointObservation i₀.2.val i₀.1 (periodicSampledAnchorProfileJointObservation s z p)).2)) =
      (uniformRingBlockCoordinateLaw L : Measure ℝ).prod
        ((familyCenteredRelativeLaw i₀ (fun i ↦ i.1)
          (fun i ↦ periodicRadialRankLineIndex i.1 s z i.2)).map (referenceCenteredAnchorConfiguration s z)) := by
  let R : FullAnchorInput W L → ReferenceCenteredAnchorInput i₀ × Fin L :=
    centerAtFamilyReference i₀ ∘ readRankedAnchorAssignment s z
  let P := familyCenteredRelativeLaw i₀ (fun i ↦ i.1) (fun i ↦ periodicRadialRankLineIndex i.1 s z i.2)
  let U := uniformOn (univ : Set (Fin L))
  let F := referenceCenteredAnchorConfiguration (i₀ := i₀) s z
  let G : ReferenceCenteredAnchorInput i₀ × Fin L → CircleRelativeAnchorVagueObservation × ℝ :=
    Prod.map F blockCoordinate
  have hR : Measurable R := (measurable_centerAtFamilyReference i₀).comp (measurable_readRankedAnchorAssignment s z)
  have hF : Measurable F := measurable_referenceCenteredAnchorConfiguration s z
  have hB : Measurable (blockCoordinate (L := L)) := Measurable.of_discrete
  have hG : Measurable G := hF.prodMap hB
  have : IsProbabilityMeasure P := isProbabilityMeasure_familyCenteredRelativeLaw i₀ (fun i ↦ i.1)
    (fun i ↦ measurable_periodicRadialRankLineIndex i.1 s z i.2)
    (fun i ↦ periodicRadialRankLineIndex_rotateRingBlocks i.1 s z i.2)
  have hMap : (fullOrientedLineAnchorLaw W L).map R = P.prod U :=
    map_fullOrientedLineAnchorLaw_centerAtRankReference s z i₀
  have hEq (p : FullAnchorInput W L) :
      ((fullSampledRankObservation i₀.1 s z i₀.2 p).1.2,
        (circleRelativeAnchorJointObservation i₀.2.val i₀.1 (periodicSampledAnchorProfileJointObservation s z p)).2) =
        (Prod.swap ∘ G ∘ R) p :=
    Prod.ext rfl (periodicCircleRelativeAnchorConfiguration_eq i₀ s z p)
  rw [funext hEq, ← Measure.map_map measurable_swap (hG.comp hR), ← Measure.map_map hG hR, hMap,
    ← Measure.map_prod_map P U hF hB, Measure.prod_swap]
  rfl

end NHBandPoisson
