module

public import PeriodicBands.GaussianAffineOperatorLaplace

/-! # Dimension-free affine Gaussian small balls at the actual noise standard-deviation scale -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_smallBall_chernoff (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | ‖u + B x‖ ≤ v} ≤
      Real.exp (a * v ^ 2) * (Real.sqrt (1 + 2 * a * gaussianOperatorEnergy B))⁻¹ := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let f := fun x : EuclideanSpace ℝ ι => Real.exp (-a * ‖u + B x‖ ^ 2)
  let b := Real.exp (-a * v ^ 2)
  have hLap := gaussian_affine_operator_laplace_bound B u ha
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x => (Real.exp_pos _).le)) hLap.1 b
  have hSub : {x : EuclideanSpace ℝ ι | ‖u + B x‖ ≤ v} ⊆ {x | b ≤ f x} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hSq := pow_le_pow_left₀ (norm_nonneg (u + B x)) hx 2
    exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr ha)
  have hMono := measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub
  have hb : 0 < b := Real.exp_pos _
  have hBound : μ.real {x | ‖u + B x‖ ≤ v} ≤ (∫ x, f x ∂μ) / b := by
    apply (le_div_iff₀ hb).mpr
    exact (mul_le_mul_of_nonneg_right hMono hb.le).trans (by simpa only [mul_comm] using hMark)
  have hInv : b⁻¹ = Real.exp (a * v ^ 2) := by
    dsimp only [b]
    rw [← Real.exp_neg]
    congr 1
    ring
  calc
    _ ≤ (∫ x, f x ∂μ) / b := hBound
    _ ≤ (Real.sqrt (1 + 2 * a * gaussianOperatorEnergy B))⁻¹ / b :=
      div_le_div_of_nonneg_right hLap.2 hb.le
    _ = _ := by rw [div_eq_mul_inv, hInv, mul_comm]

theorem gaussian_affine_noise_scale_smallBall (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hB : 0 < gaussianOperatorEnergy B) {v : ℝ} (hv : 0 < v) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | ‖u + B x‖ ≤ v} ≤
      Real.exp 1 * v / Real.sqrt (gaussianOperatorEnergy B) := by
  have h := gaussian_affine_smallBall_chernoff B u
    (a := (v ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg v)) hv.le
  have hvSq : v ^ 2 ≠ 0 := (sq_pos_of_pos hv).ne'
  rw [inv_mul_cancel₀ hvSq] at h
  have hE := gaussian_operator_energy_nonneg B
  have hRoot : 0 < Real.sqrt (gaussianOperatorEnergy B) := Real.sqrt_pos.mpr hB
  have hDen : 0 ≤ 1 + 2 * (v ^ 2)⁻¹ * gaussianOperatorEnergy B := by positivity
  have hSquare : (Real.sqrt (gaussianOperatorEnergy B) / v) ^ 2 ≤
      1 + 2 * (v ^ 2)⁻¹ * gaussianOperatorEnergy B := by
    rw [div_pow, Real.sq_sqrt hE, div_eq_mul_inv]
    have hPos := mul_nonneg (inv_nonneg.mpr (sq_nonneg v)) hE
    nlinarith
  have hRootBound : Real.sqrt (gaussianOperatorEnergy B) / v ≤
      Real.sqrt (1 + 2 * (v ^ 2)⁻¹ * gaussianOperatorEnergy B) :=
    (Real.le_sqrt (div_nonneg hRoot.le hv.le) hDen).mpr hSquare
  have hInv := inv_anti₀ (div_pos hRoot hv) hRootBound
  have hInv' : (Real.sqrt (1 + 2 * (v ^ 2)⁻¹ * gaussianOperatorEnergy B))⁻¹ ≤
      v / Real.sqrt (gaussianOperatorEnergy B) := by simpa only [inv_div] using hInv
  calc
    _ ≤ _ := h
    _ ≤ Real.exp 1 * (v / Real.sqrt (gaussianOperatorEnergy B)) :=
      mul_le_mul_of_nonneg_left hInv' (Real.exp_pos _).le
    _ = _ := by ring

end PeriodicBands
