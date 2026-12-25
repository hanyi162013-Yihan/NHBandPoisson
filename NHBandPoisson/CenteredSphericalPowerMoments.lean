module

public import NHBandPoisson.SphericalPowerMomentCovarianceLimit

/-! The exact mean may be subtracted without changing the Gaussian
limit. The centered fluctuations also have converging covariances. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_width_mul_sphericalPowerMomentFactor_sub_one (k : ℕ) :
    Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) * (sphericalPowerMomentFactor n k - 1)) atTop
      (𝓝 (-(∑ j ∈ Finset.range k, (j : ℝ)))) := by
  let W (n : ℕ) := ((n + 1 : ℕ) : ℝ)
  have hW : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [W]; exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  have hSlope := (hasDerivAt_sphericalPowerFactorAt_zero k).tendsto_slope.comp
    ((tendsto_inv_atTop_nhdsGT_zero.comp hW).mono_right (nhdsGT_le_nhdsNE 0))
  refine hSlope.congr fun n ↦ ?_
  simp only [Function.comp_apply, slope_def_field, sphericalPowerFactorAt_zero,
    sub_zero, div_inv_eq_mul]
  rw [sphericalPowerMomentFactor_eq_factorAt]
  exact mul_comm _ _

theorem tendsto_width_mul_sphericalPowerMomentMean_sub_factorial (k : ℕ) :
    Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) * (sphericalPowerMomentMean n k - (k.factorial : ℝ))) atTop
      (𝓝 ((k.factorial : ℝ) * (-(∑ j ∈ Finset.range k, (j : ℝ))))) := by
  refine ((tendsto_width_mul_sphericalPowerMomentFactor_sub_one k).const_mul (k.factorial : ℝ)).congr fun n ↦ ?_
  unfold sphericalPowerMomentMean
  ring

theorem tendsto_scaled_sphericalPowerMomentMean_sub_factorial (k : ℕ) :
    Tendsto (fun n ↦ Real.sqrt (((n + 1 : ℕ) : ℝ)) *
      (sphericalPowerMomentMean n k - (k.factorial : ℝ))) atTop (𝓝 0) := by
  let W (n : ℕ) := ((n + 1 : ℕ) : ℝ)
  have hW : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [W]; exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  have hFirst := tendsto_width_mul_sphericalPowerMomentFactor_sub_one k
  have hDiv := (hFirst.const_mul (k.factorial : ℝ)).mul
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW))
  rw [mul_zero] at hDiv
  refine hDiv.congr fun n ↦ ?_
  have hPos : 0 < W n := by dsimp [W]; positivity
  have hR : Real.sqrt (W n) ≠ 0 := (Real.sqrt_pos.mpr hPos).ne'
  rw [show sphericalPowerMomentMean n k - (k.factorial : ℝ) =
       (k.factorial : ℝ) * (sphericalPowerMomentFactor n k - 1) by
    unfold sphericalPowerMomentMean
    ring]
  change ((k.factorial : ℝ) * (W n * (sphericalPowerMomentFactor n k - 1))) * (Real.sqrt (W n))⁻¹ =
    Real.sqrt (W n) * ((k.factorial : ℝ) * (sphericalPowerMomentFactor n k - 1))
  field_simp
  rw [Real.sq_sqrt hPos.le]
  ring

def centeredSphericalPowerCoordinate (n k : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalPowerMoment k u - sphericalPowerMomentMean n k)

theorem continuous_centeredSphericalPowerCoordinate (n k : ℕ) :
    Continuous (centeredSphericalPowerCoordinate n k) :=
  ((continuous_sphericalPowerMoment (n + 1) k).sub continuous_const).const_mul _

theorem memLp_centeredSphericalPowerCoordinate_two (n k : ℕ) :
    MemLp (centeredSphericalPowerCoordinate n k) 2 (sphericalCoordinateShareLaw (n + 1)) :=
  ((memLp_sphericalPowerMoment_two n k).sub (memLp_const _)).const_mul _

theorem integral_centeredSphericalPowerCoordinate (n k : ℕ) :
    (∫ u, centeredSphericalPowerCoordinate n k u ∂sphericalCoordinateShareLaw (n + 1)) = 0 := by
  unfold centeredSphericalPowerCoordinate
  rw [integral_const_mul, integral_sub (integrable_sphericalPowerMoment n k) (integrable_const _),
    integral_sphericalPowerMoment, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem covariance_centeredSphericalPowerCoordinate (n k l : ℕ) :
    cov[centeredSphericalPowerCoordinate n k, centeredSphericalPowerCoordinate n l;
      sphericalCoordinateShareLaw (n + 1)] =
      ((n + 1 : ℕ) : ℝ) * cov[sphericalPowerMoment k, sphericalPowerMoment l;
        sphericalCoordinateShareLaw (n + 1)] := by
  unfold centeredSphericalPowerCoordinate
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left (integrable_sphericalPowerMoment n k),
    covariance_sub_const_right (integrable_sphericalPowerMoment n l), ← mul_assoc,
    ← pow_two, Real.sq_sqrt (by positivity)]

theorem integral_centeredSphericalPowerCoordinate_mul (n k l : ℕ) :
    (∫ u, centeredSphericalPowerCoordinate n k u * centeredSphericalPowerCoordinate n l u
      ∂sphericalCoordinateShareLaw (n + 1)) =
      ((n + 1 : ℕ) : ℝ) * cov[sphericalPowerMoment k, sphericalPowerMoment l;
        sphericalCoordinateShareLaw (n + 1)] := by
  rw [← covariance_centeredSphericalPowerCoordinate n k l,
    covariance_eq_sub (memLp_centeredSphericalPowerCoordinate_two n k)
      (memLp_centeredSphericalPowerCoordinate_two n l)]
  change _ = (∫ u, centeredSphericalPowerCoordinate n k u * centeredSphericalPowerCoordinate n l u
      ∂sphericalCoordinateShareLaw (n + 1)) -
      (∫ u, centeredSphericalPowerCoordinate n k u ∂sphericalCoordinateShareLaw (n + 1)) *
      (∫ u, centeredSphericalPowerCoordinate n l u ∂sphericalCoordinateShareLaw (n + 1))
  rw [integral_centeredSphericalPowerCoordinate, zero_mul, sub_zero]

variable {I : Type*} [Fintype I]

def centeredSphericalPowerMomentFluctuation (p : I → ℕ) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ centeredSphericalPowerCoordinate n (p i) u)

omit [Fintype I] in
theorem continuous_centeredSphericalPowerMomentFluctuation (p : I → ℕ) (n : ℕ) :
    Continuous (centeredSphericalPowerMomentFluctuation p n) :=
  (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_centeredSphericalPowerCoordinate n (p i))

def centeredSphericalPowerMomentFluctuationLaw (p : I → ℕ) (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ I) :=
  observationLaw (sphericalCoordinateShareLaw (n + 1)) (continuous_centeredSphericalPowerMomentFluctuation p n).measurable

theorem tendsto_centeredSphericalPowerMomentFluctuationLaw [DecidableEq I] (p : I → ℕ) :
    Tendsto (centeredSphericalPowerMomentFluctuationLaw p) atTop (𝓝 (sphericalPowerGaussianLaw p)) := by
  let D (n : ℕ) : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ Real.sqrt (((n + 1 : ℕ) : ℝ)) *
    (sphericalPowerMomentMean n (p i) - ((p i).factorial : ℝ)))
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_scaled_sphericalPowerMomentMean_sub_factorial (p i))
    exact h
  have hDNorm : Tendsto (fun n ↦ ‖D n‖) atTop (𝓝 0) := by simpa only [norm_zero] using hD.norm
  have hN : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  apply tendsto_observationLaw_of_dist_tendsto_zero (fun n ↦ sphericalCoordinateShareLaw (n + 1))
    (fun n ↦ (continuous_sphericalPowerMomentFluctuation p (n + 1)).measurable)
    (fun n ↦ (continuous_centeredSphericalPowerMomentFluctuation p n).measurable)
    ((tendsto_sphericalPowerMomentFluctuationLaw p).comp hN)
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hDNorm.eventually (gt_mem_nhds hε)] with n hn
  have hEq (u : Fin (n + 1) → ℝ) :
      sphericalPowerMomentFluctuation p (n + 1) u - centeredSphericalPowerMomentFluctuation p n u = D n := by
    ext i
    change Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalPowerMoment (p i) u - ((p i).factorial : ℝ)) -
      Real.sqrt (((n + 1 : ℕ) : ℝ)) * (sphericalPowerMoment (p i) u - sphericalPowerMomentMean n (p i)) = _
    dsimp [D]
    ring
  have hEmpty : {u | ε < dist (sphericalPowerMomentFluctuation p (n + 1) u)
      (centeredSphericalPowerMomentFluctuation p n u)} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    rw [Set.mem_ofPred_eq, dist_eq_norm, hEq] at hu
    exact (not_lt_of_ge hn.le) hu
  rw [hEmpty, measureReal_empty]

end NHBandPoisson
