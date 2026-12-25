module

public import NHBandPoisson.CrossoverPalmDensityCalibration
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A locally bounded reduced Palm density gives a locally finite mass
law and transfers the finite-size Jensen bound to that law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverPalmDensityMeasure (q : ℂ→ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (q z))

theorem crossoverPalmDensityMeasure_closedBall_le (q : ℂ→ℝ) (R M : ℝ)
    (hBound : ∀ z∈closedBall (0:ℂ) R,q z≤M) :
    crossoverPalmDensityMeasure q (closedBall (0:ℂ) R)≤
      ENNReal.ofReal M*volume (closedBall (0:ℂ) R) := by
  rw [crossoverPalmDensityMeasure,withDensity_apply _ measurableSet_closedBall]
  have h := lintegral_mono_ae (μ:=(volume : Measure ℂ).restrict (closedBall 0 R))
    (f:=fun z ↦ ENNReal.ofReal (q z)) (g:=fun _ ↦ ENNReal.ofReal M) (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact ENNReal.ofReal_le_ofReal (hBound z hz))
  simpa only [lintegral_const,Measure.restrict_apply_univ] using h


theorem crossoverPalmDensityMeasure_ball_real_le (q : ℂ→ℝ) {R M : ℝ}
    (hR : 0≤R) (hM : 0≤M) (hBound : ∀ z∈closedBall (0:ℂ) R,q z≤M) :
    (crossoverPalmDensityMeasure q).real (ball (0:ℂ) R)≤(M*Real.pi)*R^2 := by
  have hFinite : ENNReal.ofReal M*volume (closedBall (0:ℂ) R)≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
  have hMass : crossoverPalmDensityMeasure q (ball (0:ℂ) R)≤
      ENNReal.ofReal M*volume (closedBall (0:ℂ) R) :=
    (measure_mono ball_subset_closedBall).trans (crossoverPalmDensityMeasure_closedBall_le q R M hBound)
  calc
    _ ≤ (ENNReal.ofReal M*volume (closedBall (0:ℂ) R)).toReal :=
      ENNReal.toReal_mono hFinite hMass
    _ = _ := by
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM,Complex.volume_closedBall,
        ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR]
      change M*(R^2*(NNReal.pi:ℝ))=(M*Real.pi)*R^2
      rw [NNReal.coe_real_pi]
      ring

theorem isLocallyFiniteMeasure_crossoverPalmDensityMeasure (q : ℂ→ℝ)
    (hBound : ∀ R>0,∃ M : ℝ,∀ z∈closedBall (0:ℂ) R,q z≤M) :
    IsLocallyFiniteMeasure (crossoverPalmDensityMeasure q) := by
  constructor
  intro z
  let R := ‖z‖+1
  have hR : 0<R := by unfold R; positivity
  obtain ⟨M,hM⟩ := hBound R hR
  refine ⟨closedBall z 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  have hSub : closedBall z 1⊆closedBall (0:ℂ) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; unfold R; linarith)
  exact (measure_mono hSub).trans_lt ((crossoverPalmDensityMeasure_closedBall_le q R M hM).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top))

@[simp] theorem crossoverPalmDensityMeasure_singleton (q : ℂ→ℝ) (z : ℂ) :
    crossoverPalmDensityMeasure q {z}=0 := by
  rw [crossoverPalmDensityMeasure,withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr (measure_singleton z),lintegral_zero_measure]

theorem integral_crossoverPalmDensityMeasure_logarithmicDiskWeight
    (q : ℂ→ℝ) (hq : Measurable q) (hPos : ∀ z,0≤q z) (R : ℝ) :
    (∫ z,logarithmicDiskWeight R z ∂crossoverPalmDensityMeasure q)=
      ∫ z : ℂ,logarithmicDiskWeight R z*q z := by
  unfold crossoverPalmDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (hPos _),smul_eq_mul,mul_comm]

theorem integrable_crossoverPalmDensityMeasure_logarithmicDiskWeight
    (q : ℂ→ℝ) (hq : Measurable q) (hPos : ∀ z,0≤q z)
    (hBound : ∀ R>0,∃ M : ℝ,∀ z∈closedBall (0:ℂ) R,q z≤M)
    {R : ℝ} (hR : 0<R) :
    Integrable (logarithmicDiskWeight R) (crossoverPalmDensityMeasure q) := by
  obtain ⟨M,hM⟩ := hBound R hR
  unfold crossoverPalmDensityMeasure
  apply (integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
  have hI := (integrable_logarithmicDiskWeight hR).const_mul M
  have hF := (hq.ennreal_ofReal.ennreal_toReal).smul (measurable_logarithmicDiskWeight R)
  refine hI.mono' hF.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hPos z),smul_eq_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (hPos z) (logarithmicDiskWeight_nonneg R z))]
  by_cases hz : z∈closedBall (0:ℂ) R
  · exact mul_le_mul_of_nonneg_right (hM z hz) (logarithmicDiskWeight_nonneg R z)
  · have hZero : logarithmicDiskWeight R z=0 := by
      unfold logarithmicDiskWeight
      rw [ite_eq_right (by simpa only [mem_closedBall,dist_zero_right] using hz)]
    simp [hZero]

theorem crossover_centerPalmJensen_of_density_convergence
    (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ) (hq : Measurable q) (hPos : ∀ z,0≤q z)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ R>0,∃ M : ℝ,∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u,Tendsto (fun n ↦ p n u) atTop (𝓝 (q u)))
    (B D : ℝ) (hFinite : ∀ R>0,∀ᶠ n in atTop,
      2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z)≤R^2+B*R+D) :
    ∀ R>0,2*(∫ z,logarithmicDiskWeight R z ∂crossoverPalmDensityMeasure q)≤R^2+B*R+D := by
  intro R hR
  obtain ⟨M,hM⟩ := hBound R hR
  have h := tendsto_crossoverPalmLogarithmicIntegral (θ:=1) hR p q hp hM
    (fun u _ ↦ by simpa only [one_mul] using hLimit u)
  rw [integral_crossoverPalmDensityMeasure_logarithmicDiskWeight q hq hPos]
  simpa only [one_mul] using le_of_tendsto_of_tendsto h tendsto_const_nhds (hFinite R hR)

end NHBandPoisson
