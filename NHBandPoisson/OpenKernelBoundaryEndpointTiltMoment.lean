module

public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison
public import NHBandPoisson.OpenPathVaryingTiltBoundaryWeight

/-! The Gaussian endpoint exponential tilt has bounded moments in
addition to the bounded antisymmetric radius tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem exists_openKernelBoundaryTilt_endpointExp_four_le
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (z : ℕ → ℂ)
    (hp : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (t : ℝ) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
    let f (n : ℕ) (x : Fin (m n + 1) → ℝ) :=
      Real.exp (4 * (v n ⬝ᵥ x + t * scaledOpenPathEndpoint (W n) x))
    (∀ n, Integrable (f n) (μ n)) ∧
      ∃ J ≥ (0 : ℝ), ∀ᶠ n in atTop, (∫ x, f n x ∂μ n) ≤ Real.exp (4 * J) := by
  intro W v μ f
  let q : ℝ := 2 / 5
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hExp (n : ℕ) := openPathFlatGaussian_boundaryTilt_endpoint_exp (m n) (4 * a n) (W n) (4 * t)
  have he (n : ℕ) : (4 * a n) • openPathBoundaryDifference (m n) = (4 : ℝ) • v n := by
    change _ = (4 : ℝ) • (a n • openPathBoundaryDifference (m n))
    rw [smul_smul]
  have hEq (n : ℕ) (x : Fin (m n + 1) → ℝ) : f n x =
      Real.exp (((4 * a n) • openPathBoundaryDifference (m n)) ⬝ᵥ x +
        4 * t * scaledOpenPathEndpoint (W n) x) := by
    unfold f
    rw [he, smul_dotProduct, smul_eq_mul]
    congr 1
    ring
  refine ⟨fun n ↦ by rw [funext (hEq n)]; exact (hExp n).1, ?_⟩
  obtain ⟨K, hK, hMoment⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := q) (by norm_num [q]) (by norm_num [q])
  let J := 2 * K * B ^ 2 + 1
  refine ⟨J, by unfold J; positivity, ?_⟩
  have hEndpoint := tendsto_openPathFlatGaussian_endpointExpMoment
    (q := q) (by norm_num [q]) (by norm_num [q]) m hm W hW hp (4 * t)
  filter_upwards [hRadius, hEndpoint.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with n hRad hEnd
  have hv : (∑ i, |v n i|) ≤ B := (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
    ((mul_le_mul_of_nonneg_left hRad (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
  simp only [hEq]
  rw [(hExp n).2, he]
  simp only [smul_dotProduct, smul_eq_mul]
  have hE : (∫ x, Real.exp (4 * (v n ⬝ᵥ x)) ∂μ n) ≤ Real.exp (8 * K * B ^ 2) := by
    refine (hMoment (v n) 4).trans (Real.exp_le_exp.mpr ?_)
    have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv 2
    calc
      _ ≤ K * B ^ 2 * (4 : ℝ) ^ 2 / 2 := by gcongr
      _ = _ := by ring
  refine (mul_le_mul hE hEnd.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  have h₂ : (2 : ℝ) ≤ Real.exp 4 := (by norm_num : (2 : ℝ) ≤ 4 + 1).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold J
  ring

end NHBandPoisson
