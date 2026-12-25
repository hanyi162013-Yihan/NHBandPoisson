module

public import NHBandPoisson.CriticalRingSpatialMesoscopicLogPathEmpiricalLimit
public import NHBandPoisson.RingProfileSpatialMesoscopicMassLaw
public import NHBandPoisson.ParameterizedProbabilityMeasureTransform

/-! The actual local mass paths are obtained by a continuous
exponential transform of the empirical log paths and the profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × Segment

def spatialMesoscopicMassPathPoint (f : Profile) (η : ℝ) (p : Y) : Y :=
  (p.1,(f ((p.1:ℝ):UnitAddCircle)) • (p.2*(expSubOneQuotient.comp (η • p.2))))

theorem continuous_spatialMesoscopicMassPathPoint_joint :
    Continuous (fun q : (Profile × ℝ) × Y ↦ spatialMesoscopicMassPathPoint q.1.1 q.1.2 q.2) := by
  let X := (Profile × ℝ) × Y
  have hU : Continuous (fun q : X ↦ ((q.2.1:ℝ):UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hF : Continuous (fun q : X ↦ q.1.1 ((q.2.1:ℝ):UnitAddCircle)) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hU)
  have hη : Continuous (fun q : X ↦ q.1.2) := continuous_snd.comp continuous_fst
  have hZ : Continuous (fun q : X ↦ q.2.2) := continuous_snd.comp continuous_snd
  have hExp : Continuous (fun q : X ↦ expSubOneQuotient.comp (q.1.2 • q.2.2)) :=
    (expSubOneQuotient.continuous_postcomp (X := unitInterval)).comp (hη.smul hZ)
  exact (continuous_fst.comp continuous_snd).prodMk (hF.smul (hZ.mul hExp))

theorem continuous_spatialMesoscopicMassPathPoint (f : Profile) (η : ℝ) :
    Continuous (spatialMesoscopicMassPathPoint f η) := by
  have h : Continuous (fun p : Y ↦ ((f,η),p)) := continuous_const.prodMk continuous_id
  exact continuous_spatialMesoscopicMassPathPoint_joint.comp h

def spatialMesoscopicMassPathTransform (f : Profile) (η : ℝ) (P : ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  P.map (spatialMesoscopicMassPathPoint f η)

theorem continuous_spatialMesoscopicMassPathTransform_joint :
    Continuous (fun q : Profile × (ℝ × ProbabilityMeasure Y) ↦ spatialMesoscopicMassPathTransform q.1 q.2.1 q.2.2) := by
  have h : Continuous (fun q : Profile × (ℝ × ProbabilityMeasure Y) ↦ ((q.1,q.2.1),q.2.2)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  exact (continuous_probabilityMeasure_map_of_joint_continuous
    continuous_spatialMesoscopicMassPathPoint_joint).comp h

def spatialMesoscopicBrownianMassLaw (f : Profile) : ProbabilityMeasure Y :=
  spatialMesoscopicMassPathTransform f 0 spatialMesoscopicBrownianLaw

theorem exists_uniform_spatialMesoscopicMassPathTransform_lt_on_compact
    {K : Set Profile} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ U ∈ 𝓝 (0:ℝ), ∀ f ∈ K, ∀ η ∈ U, ∀ P : ProbabilityMeasure Y,
      levyProkhorovDist (P : Measure Y) (spatialMesoscopicBrownianLaw : Measure Y) < δ →
      levyProkhorovDist (spatialMesoscopicMassPathTransform f η P : Measure Y)
        (spatialMesoscopicBrownianMassLaw f : Measure Y) < ε :=
  exists_uniform_probabilityMeasure_transform_lt_on_compact
    continuous_spatialMesoscopicMassPathTransform_joint hK 0 spatialMesoscopicBrownianLaw hε

def ringSpatialMesoscopicMassPathEmpiricalLaw (k : ℕ) (W : ℝ) (b : Fin (k+1)) (f : Profile) :
    ProbabilityMeasure Y :=
  finEmpiricalObservationLaw k (fun j ↦
    (quadraticRingSiteTime j,circleRingMesoscopicMassPath W b (blockCoordinate j:UnitAddCircle) f))

set_option maxHeartbeats 9300000 in
theorem spatialMesoscopicMassPathPoint_logPath {W : ℝ} (hW : 0 < W)
    {k : ℕ} (b i : Fin (k+1)) (hb : 0 < b.val) (f : Profile) (hF : ∀ t, 0 < f t) :
    spatialMesoscopicMassPathPoint f (Real.sqrt ((b.val:ℝ)/W))
      (quadraticRingSiteTime i,circleRingMesoscopicLogPath W b (blockCoordinate i:UnitAddCircle) f) =
      (quadraticRingSiteTime i,circleRingMesoscopicMassPath W b (blockCoordinate i:UnitAddCircle) f) := by
  let c := Real.sqrt W/Real.sqrt (b.val:ℝ)
  let η := Real.sqrt ((b.val:ℝ)/W)
  let u := (blockCoordinate i:UnitAddCircle)
  let Z := circleRingMesoscopicLogPath W b u f
  have hb' : 0 < (b.val:ℝ) := Nat.cast_pos.mpr hb
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hb')
  have hη : η = c⁻¹ := by
    unfold η c
    rw [Real.sqrt_div hb'.le,inv_div]
  change (quadraticRingSiteTime i,(f u) • (Z*(expSubOneQuotient.comp (η • Z)))) =
    (quadraticRingSiteTime i,circleRingMesoscopicMassPath W b u f)
  refine congrArg (fun g : Segment ↦ (quadraticRingSiteTime i,g)) ?_
  ext t
  let x := f u
  let y := f (u+(((quadraticRingSiteTime b:ℝ)*(t:ℝ)):UnitAddCircle))
  change x*(Z t*expSubOneQuotient (η*Z t)) = c*(y-x)
  rw [hη,show Z t = c*(Real.log y-Real.log x) from circleRingMesoscopicLogPath_apply_of_pos _ _ _ _ hF t]
  exact mass_mul_logChord_expSubOneQuotient hc (hF _) (hF _)

theorem ringSpatialMesoscopicMassPathEmpiricalLaw_eq_transform {W : ℝ} (hW : 0 < W)
    (k : ℕ) (b : Fin (k+1)) (hb : 0 < b.val) (f : Profile) (hF : ∀ t, 0 < f t) :
    ringSpatialMesoscopicMassPathEmpiricalLaw k W b f =
      spatialMesoscopicMassPathTransform f (Real.sqrt ((b.val:ℝ)/W)) (ringSpatialMesoscopicLogPathEmpiricalLaw k W b f) := by
  unfold ringSpatialMesoscopicMassPathEmpiricalLaw spatialMesoscopicMassPathTransform ringSpatialMesoscopicLogPathEmpiricalLaw
  rw [finEmpiricalObservationLaw_map _ _ (continuous_spatialMesoscopicMassPathPoint _ _).measurable]
  congr 1
  funext i
  exact (spatialMesoscopicMassPathPoint_logPath hW b i hb f hF).symm

end NHBandPoisson
