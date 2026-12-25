module

public import NHBandPoisson.SpatialMesoscopicMassTransform

/-! The physical mesoscopic mass empirical measure is exactly the
exponentially transformed empirical log law for the same profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × ℝ

theorem finEmpiricalObservationLaw_map {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (k : ℕ) (x : Fin (k+1) → X) {T : X → Z} (hT : Measurable T) :
    (finEmpiricalObservationLaw k x).map T = finEmpiricalObservationLaw k (T ∘ x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  ext A hA
  rw [Measure.map_apply hT hA]
  simp [finEmpiricalObservationLaw,empiricalObservationLaw,Measure.smul_apply,Measure.finsetSum_apply,
    Measure.dirac_apply',hA,hA.preimage hT,Function.comp_apply]
  congr 1

theorem continuous_finEmpiricalObservationLaw {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X] (k : ℕ) :
    Continuous (finEmpiricalObservationLaw (X := X) k) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro H
  simp_rw [integral_finEmpiricalObservationLaw]
  exact (continuous_finsetSum _ (fun j _ ↦ H.continuous.comp (continuous_apply j))).const_mul _

set_option maxHeartbeats 6500000 in
theorem measurableSet_ringSpatialLogChordEmpiricalLaw_dist_gt (k : ℕ) (W : ℝ)
    (b : Fin (k+1)) (a : ℝ) :
    MeasurableSet {x : Fin (k+1) → ℝ | a < levyProkhorovDist
      (ringSpatialLogChordEmpiricalLaw k W b x : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y)} := by
  let T (x : Fin (k+1) → ℝ) (i : Fin (k+1)) := (quadraticRingSiteTime i,ringScaledLogMassChord W i b x)
  let F := finEmpiricalObservationLaw (X := Y) k
  let D (x : Fin (k+1) → Y) := levyProkhorovDist (F x : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y)
  have hT : Measurable T := Measurable.of_eval fun i ↦
    measurable_const.prodMk (measurable_ringScaledLogMassChord W i b)
  have hD : Continuous D := continuous_levyProkhorovDist_probabilityMeasure.comp
    ((continuous_finEmpiricalObservationLaw k).prodMk continuous_const)
  exact (isOpen_lt continuous_const hD).measurableSet.preimage hT

def ringProfileSpatialMesoscopicLogLaw (k : ℕ) (W : ℝ) (b : Fin (k+1)) (f : Path) : ProbabilityMeasure Y :=
  ringSpatialLogChordEmpiricalLaw k W b (fun j ↦ f (quadraticRingSiteTime j))

def ringProfileSpatialMesoscopicMassLaw (k : ℕ) (W : ℝ) (b : Fin (k+1)) (f : Path) : ProbabilityMeasure Y :=
  finEmpiricalObservationLaw k (fun j ↦
    (quadraticRingSiteTime j,(Real.sqrt W/Real.sqrt (b.val:ℝ))*
      (f (quadraticRingSiteTime (j+b))-f (quadraticRingSiteTime j))))

theorem mass_mul_logChord_expSubOneQuotient {c x y : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    let z := c*(Real.log y-Real.log x)
    x*(z*expSubOneQuotient (c⁻¹*z)) = c*(y-x) := by
  intro z
  have hArg : c⁻¹*z = Real.log y-Real.log x := by
    change c⁻¹*(c*(Real.log y-Real.log x)) = _
    rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  have hExp : y-x = x*(Real.exp (c⁻¹*z)-1) := by
    rw [hArg,Real.exp_sub,Real.exp_log hy,Real.exp_log hx,mul_sub,mul_one,
      mul_comm x,div_mul_cancel₀ _ hx.ne']
  have hFactor (v : ℝ) : Real.exp v-1 = v*expSubOneQuotient v := exp_sub_one_factor v
  rw [hExp,hFactor]
  field_simp [hc.ne']

theorem spatialMesoscopicMassPoint_logChord {W : ℝ} (hW : 0 < W)
    {k : ℕ} (b i : Fin (k+1)) (hb : 0 < b.val) (f : Path)
    (hF : ∀ j : Fin (k+1), 0 < f (quadraticRingSiteTime j)) :
    spatialMesoscopicMassPoint f (Real.sqrt ((b.val:ℝ)/W))
      (quadraticRingSiteTime i,ringScaledLogMassChord W i b (fun j ↦ f (quadraticRingSiteTime j))) =
      (quadraticRingSiteTime i,(Real.sqrt W/Real.sqrt (b.val:ℝ))*
        (f (quadraticRingSiteTime (i+b))-f (quadraticRingSiteTime i))) := by
  let x := f (quadraticRingSiteTime i)
  let y := f (quadraticRingSiteTime (i+b))
  let c := Real.sqrt W/Real.sqrt (b.val:ℝ)
  let η := Real.sqrt ((b.val:ℝ)/W)
  let z := c*(Real.log y-Real.log x)
  have hB : 0 < (b.val:ℝ) := Nat.cast_pos.mpr hb
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hB)
  have hη : η = c⁻¹ := by
    unfold η c
    rw [Real.sqrt_div hB.le,inv_div]
  change (quadraticRingSiteTime i,x*(z*expSubOneQuotient (η*z))) =
    (quadraticRingSiteTime i,c*(y-x))
  refine congrArg (fun u : ℝ ↦ (quadraticRingSiteTime i,u)) ?_
  rw [hη]
  exact mass_mul_logChord_expSubOneQuotient hc (hF i) (hF (i+b))

theorem ringProfileSpatialMesoscopicMassLaw_eq_transform {W : ℝ} (hW : 0 < W)
    (k : ℕ) (b : Fin (k+1)) (hb : 0 < b.val) (f : Path)
    (hF : ∀ j : Fin (k+1), 0 < f (quadraticRingSiteTime j)) :
    ringProfileSpatialMesoscopicMassLaw k W b f =
      spatialMesoscopicMassTransform f (Real.sqrt ((b.val:ℝ)/W)) (ringProfileSpatialMesoscopicLogLaw k W b f) := by
  unfold ringProfileSpatialMesoscopicMassLaw spatialMesoscopicMassTransform ringProfileSpatialMesoscopicLogLaw
    ringSpatialLogChordEmpiricalLaw
  rw [finEmpiricalObservationLaw_map _ _ (continuous_spatialMesoscopicMassPoint _ _).measurable]
  congr 1
  funext i
  exact (spatialMesoscopicMassPoint_logChord hW b i hb f hF).symm

end NHBandPoisson
