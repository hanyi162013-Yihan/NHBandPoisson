module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Approximate a compactly supported Laplace test by an average of disk
counts. This lets a disk count comparison control general continuous tests. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

noncomputable def diskSmoothedTest (f : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  (Real.pi*r^2)⁻¹ * ∫ z in ball w r, f z

/-- The disk count of a finite configuration, allowing repeated points. -/
noncomputable def configurationDiskCount {J : Type*} [Fintype J]
    (w : J → ℂ) (z : ℂ) (r : ℝ) : ℝ :=
  ∑ j, (ball z r).indicator (fun _ ↦ (1:ℝ)) (w j)

theorem sum_diskSmoothedTest_eq_integral_configurationDiskCount {J : Type*} [Fintype J]
    (w : J → ℂ) (f : ℂ → ℝ) (hf : Integrable f) (r : ℝ) :
    (∑ j, diskSmoothedTest f r (w j)) =
      (Real.pi*r^2)⁻¹ * ∫ z, f z * configurationDiskCount w z r := by
  classical
  unfold diskSmoothedTest
  rw [← Finset.mul_sum]
  congr 1
  let g (j : J) := (ball (w j) r).indicator f
  have hg (j : J) : Integrable (g j) := hf.indicator measurableSet_ball
  have h (j : J) : (∫ z in ball (w j) r, f z) = ∫ z, g j z := by
    rw [integral_indicator measurableSet_ball]
  simp_rw [h]
  rw [← integral_finsetSum _ (fun j _ ↦ hg j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change (∑ j, g j z) = f z * (∑ j, (ball z r).indicator (fun _ ↦ (1:ℝ)) (w j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : z ∈ ball (w j) r
  · have hw : w j ∈ ball z r := by simpa only [mem_ball, dist_comm (w j) z] using hz
    simp [g,hz,hw]
  · have hw : w j ∉ ball z r := by simpa only [mem_ball, dist_comm (w j) z] using hz
    simp [g,hz,hw]

private theorem volumeReal_complex_ball (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure ℂ).real (ball w r) = Real.pi*r^2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal]
  exact mul_comm _ _

/-- The error of disk smoothing is bounded by the oscillation on that disk. -/
theorem abs_diskSmoothedTest_sub_le {f : ℂ→ℝ} (hf : Continuous f)
    (hC : HasCompactSupport f) {r ε : ℝ} (hr : 0<r) (w : ℂ)
    (hClose : ∀ z∈ball w r,|f z-f w|≤ε) :
    |diskSmoothedTest f r w-f w|≤ε := by
  let B := ball w r
  let v := Real.pi*r^2
  have hv : 0 < v := by unfold v; positivity
  have hV : (volume : Measure ℂ).real B = v := volumeReal_complex_ball w hr
  have hFin : (volume : Measure ℂ) B < ∞ := measure_ball_lt_top
  have hi : IntegrableOn f B := (hf.integrable_of_hasCompactSupport hC).integrableOn
  have hconst : IntegrableOn (fun _ : ℂ ↦ f w) B :=
    integrableOn_const hFin.ne
  have hSub : IntegrableOn (fun z ↦ f z - f w) B := hi.sub hconst
  have hE : diskSmoothedTest f r w - f w = v⁻¹ * ∫ z in B, (f z - f w) := by
    unfold diskSmoothedTest
    change v⁻¹*(∫ z in B, f z) - f w = _
    rw [integral_sub hi hconst]
    change _ = v⁻¹*((∫ z in B, f z) - ∫ z in B, (fun _ : ℂ ↦ f w) z)
    rw [setIntegral_const, smul_eq_mul, hV, mul_sub, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
  have hBound : (∫ z in B, ‖f z-f w‖) ≤ ε*v := by
    calc
      _ ≤ ∫ _z in B, ε := by
        apply integral_mono_ae hSub.norm (integrableOn_const hFin.ne)
        filter_upwards [ae_restrict_mem (s := B) measurableSet_ball] with z hz
        simpa only [Real.norm_eq_abs] using hClose z hz
      _ = _ := by rw [setIntegral_const, smul_eq_mul, hV, mul_comm]
  rw [hE, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
  calc
    _ ≤ v⁻¹ * (∫ z in B, ‖f z-f w‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hv.le)).trans_eq ?_
      rw [mul_comm ε v, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

/-- A compactly supported continuous test is uniformly approximated by its
planar disk averages as the smoothing radius tends to zero. -/
theorem diskSmoothedTest_uniform_approx {f : ℂ → ℝ} (hf : Continuous f)
    (hC : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, 0 < r → r ≤ ρ → ∀ w,
      |diskSmoothedTest f r w - f w| ≤ ε := by
  have hUni : UniformContinuous f := hC.uniformContinuous_of_continuous hf
  obtain ⟨ρ,hρ,hClose⟩ := Metric.uniformContinuous_iff.mp hUni ε hε
  refine ⟨ρ,hρ,?_⟩
  intro r hr hrρ w
  apply abs_diskSmoothedTest_sub_le hf hC hr w
  intro z hz
  exact (by simpa only [Real.dist_eq] using hClose ((mem_ball.mp hz).trans_le hrρ)
    : |f z-f w|<ε).le

theorem abs_diskSmoothedTest_sub_le_of_lipschitz {f : ℂ→ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hC : HasCompactSupport f) {r : ℝ} (hr : 0<r) (w : ℂ) :
    |diskSmoothedTest f r w-f w|≤(K:ℝ)*r := by
  apply abs_diskSmoothedTest_sub_le hf.continuous hC hr w
  exact fun z hz ↦
    ((Real.dist_eq _ _).symm ▸ hf.dist_le_mul z w).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le K.coe_nonneg)

theorem diskSmoothedTest_eq_zero_of_radius {f : ℂ → ℝ} {R r : ℝ}
    (hF : ∀ z : ℂ, R < ‖z‖ → f z = 0) {w : ℂ} (hw : R+r ≤ ‖w‖) :
    diskSmoothedTest f r w = 0 := by
  unfold diskSmoothedTest
  have h : (∫ z in ball w r, f z) = 0 := by
    calc
      _ = ∫ _z in ball w r, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz
        apply hF
        have hDist : ‖z-w‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz
        have hNorm := norm_sub_norm_le w z
        rw [norm_sub_rev] at hNorm
        linarith
      _ = _ := by simp
  rw [h,mul_zero]

end NHBandPoisson
