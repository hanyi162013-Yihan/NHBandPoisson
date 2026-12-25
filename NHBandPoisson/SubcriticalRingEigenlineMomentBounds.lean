module

public import NHBandPoisson.QuadraticRingMassSecondOrderMoments
public import NHBandPoisson.RingEigenlinePolynomialTests

/-! Uniform bounds on the moments of the actual finite-eigenline
participation readout follow from enlarging the Gibbs clipping cube. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 8000000 in
theorem exists_eventually_integral_pow_rightEigenline_blockMassSecondOrder_fst_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (p : ℕ) (hp : 0 < p) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      (∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^p
        ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) ≤ B := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let M (n : ℕ) : ℝ := (k n+1:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hM₁ (n : ℕ) : 1 ≤ M n := by
    change (1:ℝ) ≤ ((k n+1:ℕ):ℝ)
    exact_mod_cast Nat.succ_pos (k n)
  have hqLim : Tendsto q atTop (𝓝 0) :=
    squeeze_zero hq (fun n ↦ le_mul_of_one_le_left (hq n) (hM₁ n)) hEnergy
  have hBulk : ∀ᶠ n in atTop, q n ≤ 1-(1/2:ℝ) :=
    (hqLim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1-1/2))).mono fun _ h ↦ h.le
  have hS : ∀ᶠ n in atTop, M n/W n ≤ 1 :=
    (hScale.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hE : ∀ᶠ n in atTop, M n*q n ≤ 1 :=
    (hEnergy.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨K,hK,d,hd,hCmp⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    m k z hk hz hWidth hBulk zero_le_one zero_le_one hS hE p
  obtain ⟨C,hC,hMoment⟩ := exists_integral_pow_quadraticRingBlockMassSecondOrder_fst_le
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (2*p) (by omega)
  refine ⟨1+K*Real.sqrt C,by positivity,?_⟩
  filter_upwards [hCmp,hS,hBulk,hd.eventually (Iio_mem_nhds zero_lt_one)] with n hCn hSn hBn hdn
  let ψ (y : RingIncrements (k n+1)) := (ringBlockMassSecondOrderObservation (k n) (W n) y).1^p
  have hψ : Measurable ψ := (measurable_ringBlockMassSecondOrderObservation _ _).fst.pow_const p
  have hBound (y : RingIncrements (k n+1)) : |ψ y| ≤ (W n)^p := by
    obtain ⟨h₀,h₁,h₂⟩ := ringBlockMassSecondOrderObservation_order (k n) (hW n).le y
    rw [abs_of_nonneg (pow_nonneg (h₀.trans h₁) p)]
    exact pow_le_pow_left₀ (h₀.trans h₁) h₂ p
  have hLen : M n ≤ W n := by simpa only [one_mul] using (div_le_iff₀ (hW n)).mp hSn
  have hQ := hMoment (hq n) hBn (hW n) (k n) hLen
  have hQ' : (∫ y, ψ y^2 ∂(quadraticRingGaussianIncrementLaw (q n) (W n) (k n) :
      Measure (RingIncrements (k n+1)))) ≤ C := by
    simpa only [ψ,← pow_mul,Nat.mul_comm p 2] using hQ
  exact (le_abs_self _).trans ((hCn ψ hψ hBound).trans
    (add_le_add hdn.le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ') hK.le)))

theorem exists_eventually_integral_pow_leftEigenline_blockMassSecondOrder_fst_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (p : ℕ) (hp : 0 < p) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      (∫ y, (ringBlockMassSecondOrderObservation (k n) ((m n+2:ℕ):ℝ) y).1^p
        ∂(leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))) ≤ B := by
  simp only [leftEigenlineIncrementLaw_eq_right_conj]
  exact exists_eventually_integral_pow_rightEigenline_blockMassSecondOrder_fst_le m k
    (fun n ↦ Complex.conjCLE (z n)) hk (fun n ↦ by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hz n)
    hWidth hScale (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hEnergy) p hp

end NHBandPoisson
