module

public import NHBandPoisson.CrossoverLogarithmicDiskIntegral
public import NHBandPoisson.CrossoverDiskCountCalibration

/-! The pair calibration with the finite-size Jensen input tested
against the microscopic Palm densities. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverPalmLogarithmicIntegral
    {R M θ : ℝ} (hR : 0<R) (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u∈closedBall (0:ℂ) R,Tendsto (fun n ↦ p n u) atTop (𝓝 (θ*q u))) :
    Tendsto (fun n ↦ 2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z)) atTop
      (𝓝 (θ*(2*(∫ z : ℂ,logarithmicDiskWeight R z*q z)))) := by
  have h := (tendsto_logarithmicDiskWeight_integral_of_locally_bounded hR
    p (fun z ↦ θ*q z) hp hBound hLimit).const_mul (2:ℝ)
  have hEq : (∫ z : ℂ,logarithmicDiskWeight R z*(θ*q z))=
      θ*(∫ z : ℂ,logarithmicDiskWeight R z*q z) := by
    simp_rw [mul_left_comm _ θ]
    exact integral_const_mul _ _
  simpa only [hEq,mul_left_comm (2:ℝ) θ] using h

/-- Pointwise convergence on each disk with an eventual local density
bound suffices for the Jensen half of the pair calibration. -/
theorem crossover_pairMultiplier_eq_one_of_palmDensities
    (p : ℕ→ℂ→ℝ) (q : ℂ→ℝ) (B : ℝ→ℝ) (θ C D : ℝ)
    (hp : ∀ᶠ n in atTop,Measurable (p n))
    (hBound : ∀ R>0,∃ M : ℝ,∀ᶠ n in atTop,∀ u∈closedBall (0:ℂ) R,‖p n u‖≤M)
    (hLimit : ∀ u : ℂ,Tendsto (fun n ↦ p n u) atTop (𝓝 (θ*q u)))
    (hJensen : ∀ R>0,∀ᶠ n in atTop,
      2*(∫ z : ℂ,logarithmicDiskWeight R z*p n z)≤R^2+C*R+D)
    (hA : Tendsto (fun s : ℝ ↦
      (2*(∫ z : ℂ,logarithmicDiskWeight (Real.sqrt s) z*q z))/s) atTop (𝓝 1))
    (hB : Tendsto (fun s ↦ B s/s^2) atTop (𝓝 1))
    (hVar : ∀ᶠ s in atTop,0≤θ*B s+s-s^2) : θ=1 := by
  let A (s : ℝ) := 2*(∫ z : ℂ,logarithmicDiskWeight (Real.sqrt s) z*q z)
  let E (s : ℝ) := C*Real.sqrt s+D
  have hInv : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hE : Tendsto (fun s ↦ E s/s) atTop (𝓝 0) := by
    have h := ((hInv.comp Real.tendsto_sqrt_atTop).const_mul C).add (hInv.const_mul D)
    simp only [Function.comp_apply,mul_zero,add_zero] at h
    refine h.congr fun s ↦ ?_
    unfold E
    rw [add_div,mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv D]
  refine crossover_pairMultiplier_eq_one A B E θ hA hB hE ?_ hVar
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  let R := Real.sqrt s
  have hR : 0<R := Real.sqrt_pos.mpr hs
  obtain ⟨M,hM⟩ := hBound R hR
  have h := le_of_tendsto_of_tendsto
    (tendsto_crossoverPalmLogarithmicIntegral hR p q hp hM (fun u _ ↦ hLimit u))
    tendsto_const_nhds (hJensen R hR)
  change θ*A s≤R^2+C*R+D at h
  rw [Real.sq_sqrt hs.le] at h
  simpa only [E,add_assoc] using h

end NHBandPoisson
