module

public import NHBandPoisson.OpenPathTiltedBoundaryWeight
public import NHBandPoisson.OpenPathBoundaryTiltEndpointLaw

/-! The boundary error has a vanishing Gaussian second moment under
both the radius tilt and a fixed endpoint exponential tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem openPathFlatGaussian_boundaryTilt_endpoint_exp (n : ℕ) (a W t : ℝ) :
    let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 n).map (fun x ↦ x.ofLp)
    let v := a • openPathBoundaryDifference n
    let S := scaledOpenPathEndpoint (n := n) W
    Integrable (fun x ↦ Real.exp (v ⬝ᵥ x + t * S x)) μ ∧
      (∫ x, Real.exp (v ⬝ᵥ x + t * S x) ∂μ) =
        (∫ x, Real.exp (v ⬝ᵥ x) ∂μ) * ∫ x, Real.exp (t * S x) ∂μ := by
  intro μ v S
  let F (u : ℝ) := Real.exp (t * ((Real.sqrt W)⁻¹ * u))
  have hF : Measurable F := by unfold F; fun_prop
  have hI : Integrable (fun x : Fin (n + 1) → ℝ ↦ F (∑ i, x i)) μ :=
    (openPathFlatGaussian_endpointExpMoment (q := 2 / 5) (by norm_num) (by norm_num) W n t).1
  have h := openPathFlatGaussian_boundaryTilt_sum_test n a hF hI
  simp_rw [Real.exp_add]
  exact h

theorem tendsto_openPathFlatGaussian_varyingTilt_boundaryWeight_sq
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (W T : ℕ → ℝ)
    (hW : ∀ n, 0 < W n) (hT : ∀ n, 0 ≤ T n)
    (hp : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0)) (a : ℕ → ℝ) (t : ℝ)
    {B : ℝ} (hBound : ∀ᶠ n in atTop, (∑ i, |(a n • openPathBoundaryDifference (m n)) i|) ≤ B) :
    let v (n : ℕ) := a n • openPathBoundaryDifference (m n)
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
    let ψ (n : ℕ) (x : Fin (m n + 1) → ℝ) := Real.exp (v n ⬝ᵥ x) * openPathTiltedBoundaryWeight (W n) (T n) t x
    (∀ n, Integrable (fun x ↦ ψ n x ^ 2) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x, ψ n x ^ 2 ∂μ n) atTop (𝓝 0) := by
  intro v μ ψ
  let r : ℝ := 2 / 5
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let A := 2 * Real.exp (1 / (2 * (2 * (1 - r) / 9))) * (Nat.factorial 8 : ℝ)
  let f (n : ℕ) (x : Fin (m n + 1) → ℝ) := v n ⬝ᵥ x + t * scaledOpenPathEndpoint (W n) x
  have hf (n : ℕ) : Measurable (f n) := by unfold f dotProduct scaledOpenPathEndpoint; fun_prop
  have hExp (n : ℕ) := openPathFlatGaussian_boundaryTilt_endpoint_exp (m n) (4 * a n) (W n) (4 * t)
  have hExp' (n : ℕ) (x : Fin (m n + 1) → ℝ) : Real.exp (4 * f n x) =
      Real.exp (((4 * a n) • openPathBoundaryDifference (m n)) ⬝ᵥ x +
        (4 * t) * scaledOpenPathEndpoint (W n) x) := by
    unfold f
    rw [show (4 * a n) • openPathBoundaryDifference (m n) = (4 : ℝ) • v n by unfold v; rw [smul_smul]]
    simp only [smul_dotProduct, smul_eq_mul]
    congr 1
    ring
  have hI (n : ℕ) : Integrable (fun x ↦ Real.exp (4 * f n x)) (μ n) := by
    simp_rw [hExp']
    exact (hExp n).1
  have hψEq (n : ℕ) (x : Fin (m n + 1) → ℝ) :
      ψ n x = openPathBoundaryWeight (T n) x * Real.exp (f n x) := by
    unfold ψ f openPathTiltedBoundaryWeight
    rw [Real.exp_add]
    ring
  have hC (n : ℕ) := integral_openPathFlatGaussian_boundaryWeight_mul_exp_sq_le
    (q := r) (by norm_num [r]) (by norm_num [r]) (hT n) (m n) (f n) (hf n) (hI n)
  refine ⟨fun n ↦ by simp_rw [hψEq]; exact (hC n).1, ?_⟩
  obtain ⟨K, hK, hMoment⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := r) (by norm_num [r]) (by norm_num [r])
  let J := 2 * Real.exp (8 * K * B ^ 2)
  have hEndpoint := tendsto_openPathFlatGaussian_endpointExpMoment
    (q := r) (by norm_num [r]) (by norm_num [r]) m hm W hW hp (4 * t)
  have hBd : ∀ᶠ n in atTop, (∫ x, Real.exp (4 * f n x) ∂μ n) ≤ J := by
    filter_upwards [hEndpoint.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)), hBound] with n hn hv
    simp_rw [hExp']
    rw [(hExp n).2]
    have h : (∫ x, Real.exp (((4 * a n) • openPathBoundaryDifference (m n)) ⬝ᵥ x) ∂μ n) ≤
        Real.exp (8 * K * B ^ 2) := by
      have he : (4 * a n) • openPathBoundaryDifference (m n) = (4 : ℝ) • v n := by
        unfold v
        rw [smul_smul]
      simp_rw [he, smul_dotProduct, smul_eq_mul]
      refine (hMoment (v n) 4).trans (Real.exp_le_exp.mpr ?_)
      have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv 2
      calc
        _ ≤ K * B ^ 2 * (4 : ℝ) ^ 2 / 2 := by gcongr
        _ = _ := by ring
    exact (mul_le_mul h hn.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (m n) 1) hm)
  have hM₁ (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m n))
  have hL : Tendsto (fun n ↦ A / M n ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hM₁ n)
      (by norm_num : (2 : ℕ) ≠ 0)) hM)).const_mul A
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
  have h := ((Real.continuous_sqrt.tendsto 0).comp hL).mul_const (Real.sqrt J)
  simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ h
  filter_upwards [hBd] with n hn
  simp_rw [hψEq]
  exact (hC n).2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _))

end NHBandPoisson
