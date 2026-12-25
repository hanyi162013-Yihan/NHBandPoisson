module

public import NHBandPoisson.SphericalEntropyPowerFluctuations
public import NHBandPoisson.CenteredSphericalPowerMoments

/-! Joint fluctuations centered at the exact finite-width mean
of each coordinate. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*}

def centeredSphericalEntropyPowerCoordinate (p : I → ℕ) (n : ℕ) :
    Option I → (Fin (n + 1) → ℝ) → ℝ
  | none => centeredSphericalEntropyFluctuation n
  | some i => centeredSphericalPowerCoordinate n (p i)

theorem continuous_centeredSphericalEntropyPowerCoordinate (p : I → ℕ) (n : ℕ) (i : Option I) :
    Continuous (centeredSphericalEntropyPowerCoordinate p n i) := by
  cases i with
  | none => exact continuous_centeredSphericalEntropyFluctuation n
  | some i => exact continuous_centeredSphericalPowerCoordinate n (p i)

theorem memLp_centeredSphericalEntropyPowerCoordinate_two (p : I → ℕ) (n : ℕ) (i : Option I) :
    MemLp (centeredSphericalEntropyPowerCoordinate p n i) 2 (sphericalCoordinateShareLaw (n + 1)) := by
  cases i with
  | none => exact memLp_centeredSphericalEntropyFluctuation_two n
  | some i => exact memLp_centeredSphericalPowerCoordinate_two n (p i)

theorem integral_centeredSphericalEntropyPowerCoordinate (p : I → ℕ) (n : ℕ) (i : Option I) :
    (∫ u, centeredSphericalEntropyPowerCoordinate p n i u ∂sphericalCoordinateShareLaw (n + 1)) = 0 := by
  cases i with
  | none => exact integral_centeredSphericalEntropyFluctuation n
  | some i => exact integral_centeredSphericalPowerCoordinate n (p i)

def centeredSphericalEntropyPowerFluctuation (p : I → ℕ) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun i ↦ centeredSphericalEntropyPowerCoordinate p n i u)

theorem continuous_centeredSphericalEntropyPowerFluctuation (p : I → ℕ) (n : ℕ) :
    Continuous (centeredSphericalEntropyPowerFluctuation p n) :=
  (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_centeredSphericalEntropyPowerCoordinate p n i)

variable [Fintype I]

def centeredSphericalEntropyPowerFluctuationLaw (p : I → ℕ) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Option I)) :=
  observationLaw (sphericalCoordinateShareLaw (n + 1))
    (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable

theorem tendsto_centeredSphericalEntropyPowerFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (centeredSphericalEntropyPowerFluctuationLaw p) atTop
      (𝓝 (sphericalEntropyPowerGaussianLaw p)) := by
  let d (n : ℕ) : Option I → ℝ := fun
    | none => Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalEntropyDeficitMean n - sphericalEntropyDeficitLimit)
    | some i => Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalPowerMomentMean n (p i) - ((p i).factorial : ℝ))
  let D (n : ℕ) : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (d n)
  have hD : Tendsto D atTop (𝓝 0) := by
    have h : Tendsto d atTop (𝓝 (0 : Option I → ℝ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      cases i with
      | none => exact tendsto_sqrtWidth_mul_entropyMean_sub_limit
      | some i => exact tendsto_scaled_sphericalPowerMomentMean_sub_factorial (p i)
    exact (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).continuousAt.tendsto.comp h
  have hDNorm : Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0) := by simpa only [norm_zero] using hD.norm
  apply tendsto_observationLaw_of_dist_tendsto_zero (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    (fun n ↦ (continuous_sphericalEntropyPowerFluctuation p (n + 1)).measurable)
    (fun n ↦ (continuous_centeredSphericalEntropyPowerFluctuation p n).measurable)
    ((tendsto_sphericalEntropyPowerFluctuationLaw p).comp (tendsto_add_atTop_nat 1))
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hDNorm.eventually (gt_mem_nhds hε)] with n hn
  have hEq (u : Fin (n + 1) → ℝ) :
      sphericalEntropyPowerFluctuation p (n + 1) u - centeredSphericalEntropyPowerFluctuation p n u = D n := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    cases i with
    | none =>
      change sphericalEntropyFluctuation (n + 1) u - centeredSphericalEntropyFluctuation n u = d n none
      dsimp [sphericalEntropyFluctuation, centeredSphericalEntropyFluctuation, d]
      ring
    | some i =>
      change sphericalPowerMomentFluctuation p (n + 1) u i - centeredSphericalPowerCoordinate n (p i) u =
        d n (some i)
      dsimp [sphericalPowerMomentFluctuation, centeredSphericalPowerCoordinate, d]
      ring
  have hEmpty : {u | ε < dist (sphericalEntropyPowerFluctuation p (n + 1) u)
      (centeredSphericalEntropyPowerFluctuation p n u)} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    rw [Set.mem_ofPred_eq, dist_eq_norm, hEq] at hu
    exact (not_lt_of_ge hn.le) hu
  rw [hEmpty, measureReal_empty]

end NHBandPoisson
