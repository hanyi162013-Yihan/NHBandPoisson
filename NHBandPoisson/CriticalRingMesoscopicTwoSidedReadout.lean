module

public import NHBandPoisson.CriticalRingWindowMovingMesoscopicMassPath

/-! Splitting a growing arc of length twice the desired radius
gives the two physically rescaled mass paths at its midpoint. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def centeredRingMesoscopicMassJointLaw {L : ℕ} (P : ProbabilityMeasure Profile)
    (W : ℝ) (b : Fin L) (u : UnitAddCircle) : ProbabilityMeasure (Profile × (Segment × Segment)) :=
  let c := Real.sqrt (W/(L:ℝ))
  (centeredCircleMassZoomJointLaw P u (quadraticRingSiteTime b:ℝ)).map
    (fun p ↦ (p.1,c • p.2.1,c • p.2.2))

theorem circleRingMesoscopicMassPath_eq_smul_circleZoom {L : ℕ} (W : ℝ) (hW : 0 < W)
    (b : Fin L) (hb : 0 < b.val) (u : UnitAddCircle) (f : Profile) :
    circleRingMesoscopicMassPath W b u f =
      Real.sqrt (W/(L:ℝ)) • circleMassBrownianZoomPath u (quadraticRingSiteTime b:ℝ) f := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr b.pos
  have hB : 0 < (b.val:ℝ) := Nat.cast_pos.mpr hb
  unfold circleRingMesoscopicMassPath circleMassBrownianZoomPath
  rw [smul_smul,abs_of_nonneg (quadraticRingSiteTime b).2.1]
  congr 1
  change Real.sqrt W/Real.sqrt (b.val:ℝ) =
    Real.sqrt (W/(L:ℝ))*(Real.sqrt ((b.val:ℝ)/(L:ℝ)))⁻¹
  rw [Real.sqrt_div hW.le,Real.sqrt_div hB.le,inv_div]
  field_simp [(Real.sqrt_pos.mpr hL).ne',(Real.sqrt_pos.mpr hB).ne']

theorem circleRingMesoscopicMassJointLaw_map_midpoint {L : ℕ} (P : ProbabilityMeasure Profile)
    (W : ℝ) (hW : 0 < W) (b b₂ : Fin L) (hb : 0 < b.val) (hDouble : b₂.val = 2*b.val)
    (u : UnitAddCircle) :
    (circleRingMesoscopicMassJointLaw P W b₂ (u+((-(quadraticRingSiteTime b:ℝ)):UnitAddCircle))).map
      circleMassZoomSplit = centeredRingMesoscopicMassJointLaw P W b u := by
  let h := (quadraticRingSiteTime b:ℝ)
  let v := u+((-h:ℝ):UnitAddCircle)
  let c := Real.sqrt (W/(L:ℝ))
  let F (f : Profile) := (f,circleRingMesoscopicMassPath W b₂ v f)
  let G (f : Profile) := (f,circleMassBrownianZoomPath u h f,circleMassBrownianZoomPath u (-h) f)
  let C (p : Profile × (Segment × Segment)) := (p.1,c • p.2.1,c • p.2.2)
  have hF : Measurable F := (continuous_id.prodMk (continuous_circleRingMesoscopicMassPath _ _ _)).measurable
  have hG : Measurable G := (continuous_id.prodMk ((continuous_circleMassBrownianZoomPath _ _).prodMk
    (continuous_circleMassBrownianZoomPath _ _))).measurable
  have hC : Measurable C := by
    unfold C
    fun_prop
  have hh : 0 < h := div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr b.pos)
  have h₂ : (quadraticRingSiteTime b₂:ℝ) = 2*h := by
    change (b₂.val:ℝ)/(L:ℝ) = 2*((b.val:ℝ)/(L:ℝ))
    rw [hDouble,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have hb₂ : 0 < b₂.val := by omega
  have hEq : circleMassZoomSplit ∘ F = C ∘ G := by
    funext f
    have hPath := circleRingMesoscopicMassPath_eq_smul_circleZoom W hW b₂ hb₂ v f
    rw [h₂] at hPath
    change (f,brownianMidpointBranch true (circleRingMesoscopicMassPath W b₂ v f),
      brownianMidpointBranch false (circleRingMesoscopicMassPath W b₂ v f)) =
      (f,c • circleMassBrownianZoomPath u h f,c • circleMassBrownianZoomPath u (-h) f)
    rw [hPath,map_smul,map_smul,branch_circleMassBrownianZoomPath u hh,branch_circleMassBrownianZoomPath u hh]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure Profile).map F).map circleMassZoomSplit = ((P : Measure Profile).map G).map C
  rw [Measure.map_map continuous_circleMassZoomSplit.measurable hF,Measure.map_map hC hG,hEq]

end NHBandPoisson
