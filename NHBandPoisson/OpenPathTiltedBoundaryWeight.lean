module

public import NHBandPoisson.OpenPathBoundaryWeight
public import NHBandPoisson.OpenPathFlatEndpointExponentialMoment
public import Mathlib.MeasureTheory.Function.L2Space

/-! The diffuse boundary error remains negligible with a fixed
exponential tilt of the endpoint Gaussian. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

def openPathTiltedBoundaryWeight {n : ℕ} (W T t : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  openPathBoundaryWeight T x * Real.exp (t * scaledOpenPathEndpoint W x)

theorem measurable_openPathTiltedBoundaryWeight (n : ℕ) (W T t : ℝ) :
    Measurable (openPathTiltedBoundaryWeight (n := n) W T t) := by
  unfold openPathTiltedBoundaryWeight scaledOpenPathEndpoint
  exact (measurable_openPathBoundaryWeight n T).mul (by fun_prop)

theorem openPathTiltedBoundaryWeight_nonneg {n : ℕ} (W T t : ℝ) (x : Fin (n + 1) → ℝ) :
    0 ≤ openPathTiltedBoundaryWeight W T t x :=
  mul_nonneg (openPathBoundaryWeight_nonneg _ _) (Real.exp_pos _).le

theorem integral_openPathFlatGaussian_boundaryWeight_mul_exp_sq_le {q T : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hT : 0 ≤ T) (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Measurable f)
    (hExp : Integrable (fun x ↦ Real.exp (4 * f x))
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let ψ (x : Fin (n + 1) → ℝ) := openPathBoundaryWeight T x * Real.exp (f x)
    let A := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9))) * (Nat.factorial 8 : ℝ)
    Integrable (fun x ↦ ψ x ^ 2) μ ∧
      (∫ x, ψ x ^ 2 ∂μ) ≤ Real.sqrt (A / (((n + 1 : ℕ) : ℝ) ^ 2)) *
        Real.sqrt (∫ x, Real.exp (4 * f x) ∂μ) := by
  intro μ ψ A
  let X := Fin (n + 1) → ℝ
  let L (x : X) := openPathBoundaryWeight T x ^ 2
  let R (x : X) := Real.exp (2 * f x)
  have hL : Measurable L := (measurable_openPathBoundaryWeight n T).pow_const _
  have hR : Measurable R := Real.continuous_exp.measurable.comp (hf.const_mul 2)
  have hL₀ (x : X) : 0 ≤ L x := sq_nonneg _
  have hR₀ (x : X) : 0 ≤ R x := (Real.exp_pos _).le
  have hM := integral_openPathBoundaryWeight_four_le hq hq' hT n
  have hM' : Integrable (fun x : X ↦ L x ^ 2) μ ∧
      (∫ x, L x ^ 2 ∂μ) ≤ A / (((n + 1 : ℕ) : ℝ) ^ 2) := by
    have he (x : X) : L x ^ 2 = openPathBoundaryWeight T x ^ 4 := by unfold L; ring
    simpa only [he] using (show Integrable (fun x : X ↦ openPathBoundaryWeight T x ^ 4) μ ∧
      (∫ x, openPathBoundaryWeight T x ^ 4 ∂μ) ≤ A / (((n + 1 : ℕ) : ℝ) ^ 2) from hM)
  have hR₂ (x : X) : R x ^ 2 = Real.exp (4 * f x) := by
    unfold R
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hRI : Integrable (fun x : X ↦ R x ^ 2) μ := by simpa only [hR₂] using hExp
  have hAt (x : X) : ψ x ^ 2 = L x * R x := by
    unfold ψ L R
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
  have hLL := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mpr hM'.1
  have hRR := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr hRI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ hL₀) (ae_of_all μ hR₀)
    (show MemLp L (ENNReal.ofReal 2) μ from by simpa using hLL)
    (show MemLp R (ENNReal.ofReal 2) μ from by simpa using hRR)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  simp_rw [hAt]
  refine ⟨hLL.integrable_mul hRR, hCS.trans ?_⟩
  rw [show (∫ x, R x ^ 2 ∂μ) = ∫ x, Real.exp (4 * f x) ∂μ by simp_rw [hR₂]]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM'.2) (Real.sqrt_nonneg _)

theorem integral_openPathFlatGaussian_tiltedBoundaryWeight_sq_le {q T : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hT : 0 ≤ T) (W t : ℝ) (n : ℕ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let ψ := openPathTiltedBoundaryWeight (n := n) W T t
    let A := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9))) * (Nat.factorial 8 : ℝ)
    Integrable (fun x ↦ ψ x ^ 2) μ ∧
      (∫ x, ψ x ^ 2 ∂μ) ≤ Real.sqrt (A / (((n + 1 : ℕ) : ℝ) ^ 2)) *
        Real.sqrt (∫ x, Real.exp ((4 * t) * scaledOpenPathEndpoint W x) ∂μ) := by
  intro μ ψ A
  let f (x : Fin (n + 1) → ℝ) := t * scaledOpenPathEndpoint W x
  have hf : Measurable f := by unfold f scaledOpenPathEndpoint; fun_prop
  have hI : Integrable (fun x ↦ Real.exp (4 * f x)) μ := by
    simp only [f, ← mul_assoc]
    exact (openPathFlatGaussian_endpointExpMoment hq hq' W n (4 * t)).1
  have h : Integrable (fun x ↦ ψ x ^ 2) μ ∧
      (∫ x, ψ x ^ 2 ∂μ) ≤ Real.sqrt (A / (((n + 1 : ℕ) : ℝ) ^ 2)) *
        Real.sqrt (∫ x, Real.exp (4 * f x) ∂μ) :=
    integral_openPathFlatGaussian_boundaryWeight_mul_exp_sq_le hq hq' hT n f hf hI
  simpa only [f, ← mul_assoc] using h

theorem tendsto_openPathFlatGaussian_tiltedBoundaryWeight_sq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W T : ℕ → ℝ)
    (hW : ∀ n, 0 < W n) (hT : ∀ n, 0 ≤ T n)
    (hp : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ x, (openPathTiltedBoundaryWeight (W n) (T n) t x) ^ 2
      ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0) := by
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let A := 2 * Real.exp (1 / (2 * (2 * (1 - q) / 9))) * (Nat.factorial 8 : ℝ)
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) hk)
  have hM₁ (n : ℕ) : 1 ≤ M n := by unfold M; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k n))
  have hL : Tendsto (fun n ↦ A / M n ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hM₁ n)
      (by norm_num : (2 : ℕ) ≠ 0)) hM)).const_mul A
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using h
  have hE := tendsto_openPathFlatGaussian_endpointExpMoment hq hq' k hk W hW hp (4 * t)
  have h := ((Real.continuous_sqrt.tendsto 0).comp hL).mul ((Real.continuous_sqrt.tendsto 1).comp hE)
  simp only [Real.sqrt_zero, Real.sqrt_one, zero_mul] at h
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦
    (integral_openPathFlatGaussian_tiltedBoundaryWeight_sq_le hq hq' (hT n) (W n) t (k n)).2) h

end NHBandPoisson
