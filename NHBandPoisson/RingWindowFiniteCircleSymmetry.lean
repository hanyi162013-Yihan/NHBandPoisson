module

public import NHBandPoisson.RingMassGeometricCell

/-! Rotation and reflection preserve the complete finite interpolated
mass profile. Every circle evaluation is a measurable function of the
physical block masses by the cell formula. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem ae_ringWindowCircleMass_geometricCell {W : ℕ}
    (k : ℕ) (hk : 2 ≤ k+1) (left : Bool) (U : Set ℂ) (j : Fin (k+1)) (θ : unitInterval) :
    let P := (ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath
    ∀ᵐ f ∂(P : Measure Profile),
      f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
        ringMassGeometricCellValue (fun i ↦ f (blockCoordinate i:UnitAddCircle)) j θ := by
  intro P
  let L := k+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let c := Real.sqrt ((W:ℝ)/(L:ℝ))
  let a := Real.sqrt ((L:ℝ)/(W:ℝ))
  let E (f : Profile) (i : Fin L) := f (blockCoordinate i:UnitAddCircle)
  let S : Set Profile := {f | f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
    ringMassGeometricCellValue (E f) j θ}
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const _).measurable
    ((measurable_ringMassGeometricCellValue j θ).comp hE)
  have hPer := continuous_ringPeriodicPath.measurable
  change ∀ᵐ f ∂(P : Measure Profile), f ∈ S
  rw [show (P : Measure Profile) = (ringWindowScaledMassProbability (W := W) k left U :
    Measure C(unitInterval, ℝ)).map ringPeriodicPath from rfl]
  apply (ae_map_iff hPer.aemeasurable hS).mpr
  let F₀ := ringScaledBlockMassPath L a 0
  let G := markedRingScaledBlockMassReadout (W := W) k
  let ν := ringWindowMarkIntensity left U G
  let D := ringPeriodicPath ⁻¹' S
  have hD : MeasurableSet D := hS.preimage hPer
  have hG := measurable_markedRingScaledBlockMassReadout W k
  change ∀ᵐ f ∂normalizeMeasureOr (Measure.dirac F₀) ν, f ∈ D
  unfold normalizeMeasureOr
  by_cases h : ν univ = 0
  · rw [ite_eq_left h,ae_dirac_eq]
    have hZ : ringIncrementPathReadout L c (0:RingIncrements L) = 0 := by
      ext t
      rw [ringIncrementPathReadout_apply]
      change c*(∑ i : Fin L, (0:ℝ)*quadraticRingPrefixWeight L t i) = 0
      simp
    have hCell := ringPeriodicPath_ringScaledBlockMass_geometricCell hk c a (0:RingIncrements L) j θ
    change ringPeriodicPath (ringScaledBlockMassPath L a (ringIncrementPathReadout L c 0)) ∈ S at hCell
    rw [hZ] at hCell
    exact hCell
  · rw [ite_eq_right h,ProbabilityTheory.cond,Measure.restrict_univ]
    apply Measure.ae_smul_measure ?_ _
    change ∀ᵐ f ∂((orientedRingEigenpairCountingMeasure W L left).restrict
      (U ×ˢ (univ : Set (BandMatrix W L)))).map (G ∘ Prod.snd), f ∈ D
    apply (ae_map_iff (hG.comp measurable_snd).aemeasurable hD).mpr
    apply ae_of_all
    intro p
    let y := pinnedIncrementEquiv k (markedLogMassProfile p.2)
    change ringPeriodicPath (ringScaledBlockMassPath L a (ringIncrementPathReadout L c y)) ∈ S
    exact ringPeriodicPath_ringScaledBlockMass_geometricCell hk c a y j θ

private theorem ringWindowCircleMassLaw_map_of_geometricCell_symmetry
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {T : Profile → Profile} {V : (Fin (k+1) → ℝ) → Fin (k+1) → ℝ}
    (hT : Measurable T) (hV : Measurable V)
    (hPhysical : (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map V =
      ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U)
    (hCell : ∀ (j : Fin (k+1)) (θ : unitInterval),
      ∀ᵐ f ∂((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile),
        T f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
          ringMassGeometricCellValue (V (fun i ↦ f (blockCoordinate i:UnitAddCircle))) j θ) :
    ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath).map T =
      (ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath := by
  let L := k+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let R := ringWindowScaledMassProbability (W := m+2) k left U
  let P := R.map ringPeriodicPath
  let Q := ringWindowPhysicalBlockMassProbability (m+2) L left U
  let μ := (P : Measure Profile)
  let ν := (Q : Measure (Fin L → ℝ))
  let E (f : Profile) (i : Fin L) := f (blockCoordinate i:UnitAddCircle)
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hGrid : μ.map E = ν := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hCount (id : Fin L → Fin L))
    change (R : Measure C(unitInterval, ℝ)).map (E ∘ ringPeriodicPath) = ν.map id at h
    change ((R : Measure C(unitInterval, ℝ)).map ringPeriodicPath).map E = ν
    rw [Measure.map_map hE continuous_ringPeriodicPath.measurable,h,Measure.map_id]
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map T = μ
  apply measure_eq_of_finite_circle_evals
  intro I _ u
  choose j θ hRepr using fun i ↦ exists_circle_ringCellTime_repr (L := L) (u i)
  let A (f : Profile) (i : I) := f (u i)
  let G (x : Fin L → ℝ) (i : I) := ringMassGeometricCellValue x (j i) (θ i)
  have hA : Measurable A := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hG : Measurable G := measurable_pi_iff.mpr fun _ ↦ measurable_ringMassGeometricCellValue _ _
  have hRight : A =ᵐ[μ] G ∘ E := by
    have hAll : ∀ᵐ f ∂μ, ∀ i, A f i = G (E f) i := ae_all_iff.mpr fun i ↦ by
      have h := ae_ringWindowCircleMass_geometricCell (W := m+2) k
        (show 2 ≤ k+1 from (by decide : 2 ≤ 4).trans hk) left U (j i) (θ i)
      exact h.mono fun f hf ↦ by change f (u i) = _; rwa [hRepr i] at hf
    exact hAll.mono fun f hf ↦ funext hf
  have hLeft : A ∘ T =ᵐ[μ] (G ∘ V) ∘ E := by
    have hAll : ∀ᵐ f ∂μ, ∀ i, A (T f) i = G (V (E f)) i := ae_all_iff.mpr fun i ↦
      (hCell (j i) (θ i)).mono fun f hf ↦ by change T f (u i) = _; rwa [hRepr i] at hf
    exact hAll.mono fun f hf ↦ funext hf
  have hV' : ν.map V = ν := congrArg ProbabilityMeasure.toMeasure hPhysical
  change (μ.map T).map A = μ.map A
  rw [Measure.map_map hA hT,Measure.map_congr hLeft,Measure.map_congr hRight,
    ← Measure.map_map (hG.comp hV) hE,← Measure.map_map hG hE,hGrid,← Measure.map_map hG hV,hV']

theorem ringWindowFiniteCircleMassLaw_map_translate
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (b : Fin (k+1)) :
    let P := (ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath
    P.map (circleMassTranslate (blockCoordinate b:UnitAddCircle)) = P := by
  intro P
  refine ringWindowCircleMassLaw_map_of_geometricCell_symmetry m k hk left hU hBulk hCount
    (continuous_circleMassTranslate _).measurable (measurable_cyclicBlockMassShift b)
    (ringWindowPhysicalBlockMassProbability_map_shift b left hU) ?_
  intro j θ
  have hCell := ae_ringWindowCircleMass_geometricCell (W := m+2) k
    (show 2 ≤ k+1 from (by decide : 2 ≤ 4).trans hk) left U (j+b) θ
  filter_upwards [hCell] with f hf
  have hT : ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle)+(blockCoordinate b:UnitAddCircle) =
      ((unitIntervalRingCellTime (j+b) θ:ℝ):UnitAddCircle) := by
    rw [coe_unitIntervalRingCellTime,coe_unitIntervalRingCellTime,coe_blockCoordinate_add]
    abel
  change f (((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle)+(blockCoordinate b:UnitAddCircle)) = _
  rw [hT,hf]
  unfold ringMassGeometricCellValue cyclicBlockMassShift
  rw [add_right_comm j b (1:Fin (k+1))]

def unitIntervalRingCellComplement (θ : unitInterval) : unitInterval :=
  ⟨1-(θ:ℝ),sub_nonneg.mpr θ.2.2,sub_le_self _ θ.2.1⟩

theorem coe_unitIntervalRingCellTime_neg {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (j : Fin L) (θ : unitInterval) :
    -((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) =
      ((unitIntervalRingCellTime (-(j+1)) (unitIntervalRingCellComplement θ):ℝ):UnitAddCircle) := by
  rw [coe_unitIntervalRingCellTime,coe_unitIntervalRingCellTime,coe_blockCoordinate_neg,
    coe_blockCoordinate_add,blockCoordinate_one_eq_inv hL]
  change -((blockCoordinate j:UnitAddCircle)+(((θ:ℝ)/(L:ℝ):ℝ):UnitAddCircle)) =
    -((blockCoordinate j:UnitAddCircle)+(((1:ℝ)/(L:ℝ):ℝ):UnitAddCircle))+
      ((((1-(θ:ℝ))/(L:ℝ)):ℝ):UnitAddCircle)
  rw [sub_div,AddCircle.coe_sub]
  abel

theorem ringWindowFiniteCircleMassLaw_map_reflect
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    let P := (ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath
    P.map circleMassReflect = P := by
  intro P
  refine ringWindowCircleMassLaw_map_of_geometricCell_symmetry m k hk left hU hBulk hCount
    continuous_circleMassReflect.measurable (measurable_reflectBlockMassVector _)
    (ringWindowPhysicalBlockMassProbability_map_reflect left hU) ?_
  intro j θ
  have hk' : 2 ≤ k+1 := (by decide : 2 ≤ 4).trans hk
  have hCell := ae_ringWindowCircleMass_geometricCell (W := m+2) k hk' left U
    (-(j+1)) (unitIntervalRingCellComplement θ)
  filter_upwards [hCell] with f hf
  change f (-((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle)) = _
  rw [coe_unitIntervalRingCellTime_neg hk',hf]
  unfold ringMassGeometricCellValue reflectBlockMassVector
  have hInv : (-(j+1))+(1:Fin (k+1)) = -j := by abel
  rw [hInv]
  congr 1
  change (1-(1-(θ:ℝ)))*Real.log (f (blockCoordinate (-(j+1)):UnitAddCircle))+
    (1-(θ:ℝ))*Real.log (f (blockCoordinate (-j):UnitAddCircle)) = _
  ring

end NHBandPoisson
