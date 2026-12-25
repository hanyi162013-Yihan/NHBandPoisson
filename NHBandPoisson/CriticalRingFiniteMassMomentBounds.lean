module

public import NHBandPoisson.QuadraticRingNormalizedMassMoments
public import NHBandPoisson.RingEigenlinePolynomialTests

/-! Every fixed norm moment of the finite normalized mass profile
is bounded uniformly at critical width, for both eigenline orientations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem integrable_norm_pow_map_ringScaledBlockMassReadout
    (k : ℕ) {W : ℝ} (hW : 0 < W) (P : ProbabilityMeasure (RingIncrements (k+1))) (p : ℕ) :
    Integrable (fun f ↦ ‖f‖^p)
      (P.map (ringScaledBlockMassReadout (k+1) W) : Measure C(unitInterval, ℝ)) := by
  let S := ringScaledBlockMassReadout (k+1) W
  let F (f : C(unitInterval, ℝ)) := ‖f‖^p
  have hS : Measurable S := (continuous_ringScaledBlockMassReadout (Nat.succ_pos k) W).measurable
  have hF : Measurable F := (continuous_norm.pow p).measurable
  change Integrable F ((P : Measure (RingIncrements (k+1))).map S)
  apply (integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable).mpr
  apply integrable_of_measurable_abs_le (M := (2*((k+1:ℕ):ℝ))^p) (hF.comp hS)
  intro y
  change |‖S y‖^p| ≤ _
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ringScaledBlockMassReadout_le_length k hW y) _

set_option maxHeartbeats 7000000 in
theorem exists_eventually_integral_norm_pow_rightEigenlineScaledBlockMass_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
      (∫ f, ‖f‖^p ∂((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map S :
        Measure C(unitInterval, ℝ))) ≤ C := by
  by_cases hp : p = 0
  · refine ⟨1,zero_lt_one,Eventually.of_forall fun n ↦ ?_⟩
    simp [hp]
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let M (n : ℕ) : ℝ := (k n+1:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hM (n : ℕ) : 0 < M n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hML : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK)
  have hqLim : Tendsto q atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hML).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall hq) ?_ h
    filter_upwards [hEnergy] with n hn
    have hb : q n ≤ B/M n := (le_div_iff₀ (hM n)).mpr (by rw [mul_comm]; exact hn)
    simpa only [div_eq_mul_inv,Function.comp_apply] using hb
  have hBulk : ∀ᶠ n in atTop, q n ≤ 1-(1/2:ℝ) :=
    (hqLim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1-1/2))).mono fun _ hn ↦ hn.le
  obtain ⟨K,hK₀,d,hd,hComparison⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    m k z hk hz hWidth hBulk hA.le hB hRatio hEnergy (2*p)
  obtain ⟨C,hC,hQ⟩ := exists_integral_norm_pow_quadraticRingScaledBlockMassReadout_le
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hA (2*p) (by omega)
  refine ⟨1+K*Real.sqrt C,by positivity,?_⟩
  filter_upwards [hComparison,hRatio,hBulk,hWidth.eventually_ge_atTop (2*A),
    hd.eventually (Iio_mem_nhds zero_lt_one)] with n hCn hRn hBn hWn hdn
  let S := ringScaledBlockMassReadout (k n+1) (W n)
  let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
  let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n+1)))
  let G (f : C(unitInterval, ℝ)) := ‖f‖^p
  let F (y : RingIncrements (k n+1)) := G (S y)
  have hS : Measurable S := (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  have hG : Measurable G := (continuous_norm.pow p).measurable
  have hF : Measurable F := hG.comp hS
  have hSize : 2*M n ≤ (W n)^2 := by
    have h := (div_le_iff₀ (hW n)).mp hRn
    change M n ≤ A*W n at h
    calc
      _ ≤ 2*(A*W n) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (2*A)*W n := by ring
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hWn (hW n).le
  have hBound (y : RingIncrements (k n+1)) : |F y| ≤ (W n)^(2*p) := by
    change |‖S y‖^p| ≤ _
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _),pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_ringScaledBlockMassReadout_le_length (k n) (hW n) y).trans hSize) p
  have hSq : (∫ y, F y^2 ∂Q) ≤ C := by
    simpa only [F,G,← pow_mul,Nat.mul_comm p 2] using hQ (hq n) hBn (hW n) (k n) hRn
  dsimp only
  change (∫ f, G f ∂P.map S) ≤ _
  rw [integral_map hS.aemeasurable hG.aestronglyMeasurable]
  change (∫ y, F y ∂P) ≤ _
  exact (le_abs_self _).trans ((hCn F hF hBound).trans
    (add_le_add hdn.le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) hK₀.le)))

theorem exists_eventually_integral_norm_pow_leftEigenlineScaledBlockMass_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
      (∫ f, ‖f‖^p ∂((leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map S :
        Measure C(unitInterval, ℝ))) ≤ C := by
  simp only [leftEigenlineIncrementLaw_eq_right_conj]
  exact exists_eventually_integral_norm_pow_rightEigenlineScaledBlockMass_le m k
    (fun n ↦ Complex.conjCLE (z n)) hk hK
    (fun n ↦ by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hz n)
    hWidth hA hB hRatio (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hEnergy) p

end NHBandPoisson
