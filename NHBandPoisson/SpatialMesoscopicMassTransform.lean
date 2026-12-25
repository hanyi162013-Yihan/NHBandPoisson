module

public import NHBandPoisson.CriticalRingSpatialLogChordEmpiricalLimit
public import NHBandPoisson.CriticalRingMassZoomLaw
public import NHBandPoisson.ParameterizedProbabilityMeasureTransform

/-! The exponential conversion of a log chord is a jointly
continuous transformation of the profile, scale, and spatial law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × ℝ

def spatialMesoscopicMassPoint (f : Path) (η : ℝ) (p : Y) : Y :=
  (p.1,f p.1*(p.2*expSubOneQuotient (η*p.2)))

theorem continuous_spatialMesoscopicMassPoint_joint :
    Continuous (fun q : (Path × ℝ) × Y ↦ spatialMesoscopicMassPoint q.1.1 q.1.2 q.2) := by
  let X := (Path × ℝ) × Y
  have hF : Continuous (fun q : X ↦ q.1.1 q.2.1) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hη : Continuous (fun q : X ↦ q.1.2) := continuous_snd.comp continuous_fst
  have hZ : Continuous (fun q : X ↦ q.2.2) := continuous_snd.comp continuous_snd
  exact (continuous_fst.comp continuous_snd).prodMk
    (hF.mul (hZ.mul (expSubOneQuotient.continuous.comp (hη.mul hZ))))

theorem continuous_spatialMesoscopicMassPoint (f : Path) (η : ℝ) :
    Continuous (spatialMesoscopicMassPoint f η) := by
  have h : Continuous (fun p : Y ↦ ((f,η),p)) := continuous_const.prodMk continuous_id
  exact continuous_spatialMesoscopicMassPoint_joint.comp h

def spatialMesoscopicMassTransform (f : Path) (η : ℝ) (P : ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  P.map (spatialMesoscopicMassPoint f η)

set_option maxHeartbeats 9200000 in
theorem continuous_spatialMesoscopicMassTransform_joint :
    Continuous (fun q : Path × (ℝ × ProbabilityMeasure Y) ↦ spatialMesoscopicMassTransform q.1 q.2.1 q.2.2) := by
  have h : Continuous (fun q : Path × (ℝ × ProbabilityMeasure Y) ↦ ((q.1,q.2.1),q.2.2)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  exact (continuous_probabilityMeasure_map_of_joint_continuous
    continuous_spatialMesoscopicMassPoint_joint).comp h

def spatialMesoscopicGaussianMassLaw (f : Path) : ProbabilityMeasure Y :=
  spatialMesoscopicMassTransform f 0 spatialMesoscopicGaussianLaw

theorem continuous_spatialMesoscopicGaussianMassLaw :
    Continuous spatialMesoscopicGaussianMassLaw := by
  have h : Continuous (fun f : Path ↦ (f,((0:ℝ),spatialMesoscopicGaussianLaw))) :=
    continuous_id.prodMk continuous_const
  exact continuous_spatialMesoscopicMassTransform_joint.comp h

set_option maxHeartbeats 9000000 in
theorem exists_uniform_spatialMesoscopicMassTransform_lt_on_compact
    {K : Set Path} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ U ∈ 𝓝 (0:ℝ), ∀ f ∈ K, ∀ η ∈ U, ∀ P : ProbabilityMeasure Y,
      levyProkhorovDist (P : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y) < δ →
      levyProkhorovDist (spatialMesoscopicMassTransform f η P : Measure Y)
        (spatialMesoscopicGaussianMassLaw f : Measure Y) < ε :=
  exists_uniform_probabilityMeasure_transform_lt_on_compact
    continuous_spatialMesoscopicMassTransform_joint hK 0 spatialMesoscopicGaussianLaw hε

end NHBandPoisson
