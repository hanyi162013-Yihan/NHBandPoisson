module

public import NHBandPoisson.CrossoverGaussianHeatEquation
public import NHBandPoisson.CrossoverConeRadialLaplacian

/-! The determinant of scalar Gaussian kernels solves the flat heat
equation in the observation logarithms at every positive time. -/

@[expose] public noncomputable section

open Function ProbabilityTheory
open scoped ContDiff

namespace NHBandPoisson

private theorem crossoverConeGaussianAlternant_permSum {k : ℕ} (T : ℝ)
    (x y : Fin k → ℝ) :
    crossoverConeGaussianAlternant T x y =
      ∑ σ : Equiv.Perm (Fin k), (↑(Equiv.Perm.sign σ) : ℤ) *
        ∏ i, gaussianPDFReal (x (σ i)) T.toNNReal (y i) := by
  unfold crossoverConeGaussianAlternant
  rw [← Matrix.det_transpose]
  simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]

theorem contDiff_crossoverConeGaussianAlternant_right {k : ℕ} {n : ℕ∞ω}
    (T : ℝ) (x : Fin k → ℝ) : ContDiff ℝ n (crossoverConeGaussianAlternant T x) := by
  show ContDiff ℝ n (fun y ↦ crossoverConeGaussianAlternant T x y)
  simp_rw [crossoverConeGaussianAlternant_permSum]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro j _
  unfold gaussianPDFReal
  fun_prop

private theorem update_product_eq {k : ℕ} (f : Fin k → ℝ → ℝ)
    (x : Fin k → ℝ) (i : Fin k) (z : ℝ) :
    (∏ j, f j (update x i z j)) = (∏ j ∈ Finset.univ.erase i, f j (x j)) * f i z := by
  rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ f j (update x i z j)) (Finset.mem_univ i),
    update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

private theorem deriv_twice_gaussian_sum {I : Type*} [Fintype I] {T : ℝ} (hT : 0 < T)
    (c m : I → ℝ) (z : ℝ) :
    deriv (deriv fun y : ℝ ↦ ∑ i, c i * gaussianPDFReal (m i) T.toNNReal y) z =
      ∑ i, c i * deriv (deriv (gaussianPDFReal (m i) T.toNNReal)) z := by
  let G (i : I) := gaussianPDFReal (m i) T.toNNReal
  have hG (i : I) (y : ℝ) : DifferentiableAt ℝ (G i) y :=
    (hasDerivAt_crossoverGaussianPDF_position hT (m i) y).differentiableAt
  have hD (i : I) : Differentiable ℝ (deriv (G i)) := by
    have hEq : deriv (G i) = fun y ↦ -(y - m i) / T * G i y :=
      funext fun y ↦ (hasDerivAt_crossoverGaussianPDF_position hT (m i) y).deriv
    rw [hEq]
    exact (((differentiable_id.sub_const _).neg).div_const _).mul (hG i)
  change deriv (deriv fun y : ℝ ↦ ∑ i, c i * G i y) z = _
  have hFirst : (deriv fun y : ℝ ↦ ∑ i, c i * G i y) =
      fun y ↦ ∑ i, c i * deriv (G i) y := by
    funext y
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hG i y).hasDerivAt.const_mul (c i)).deriv
  rw [hFirst]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hD i z).hasDerivAt.const_mul (c i)).deriv

set_option maxHeartbeats 10000000 in
theorem hasDerivAt_crossoverConeGaussianAlternant_time {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x y : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ ↦ crossoverConeGaussianAlternant t x y)
      (crossoverConeFlatLaplacian (crossoverConeGaussianAlternant T x) y / 2) T := by
  classical
  let c (σ : Equiv.Perm (Fin k)) : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  let G (σ : Equiv.Perm (Fin k)) (i : Fin k) := gaussianPDFReal (x (σ i)) T.toNNReal
  let w (σ : Equiv.Perm (Fin k)) (i : Fin k) :=
    ∏ j ∈ Finset.univ.erase i, G σ j (y j)
  let d (σ : Equiv.Perm (Fin k)) (i : Fin k) := deriv (deriv (G σ i)) (y i)
  have hTime (σ : Equiv.Perm (Fin k)) :
      HasDerivAt (fun t : ℝ ↦ ∏ i, gaussianPDFReal (x (σ i)) t.toNNReal (y i))
        (∑ i, w σ i * (d σ i / 2)) T := by
    have hScalar (i : Fin k) : HasDerivAt (fun t : ℝ ↦ gaussianPDFReal (x (σ i)) t.toNNReal (y i))
        (d σ i / 2) T := by
      have h := hasDerivAt_crossoverGaussianPDF_time hT (x (σ i)) (y i)
      convert h using 1
      unfold d G
      rw [deriv_deriv_crossoverGaussianPDF_position hT]
      ring
    simpa only [w, G, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hScalar i)
  have hTimeFull : HasDerivAt (fun t : ℝ ↦ crossoverConeGaussianAlternant t x y)
      (∑ σ, c σ * (∑ i, w σ i * (d σ i / 2))) T := by
    simp_rw [crossoverConeGaussianAlternant_permSum]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ (hTime σ).const_mul (c σ)
  have hForm (i : Fin k) : (fun z : ℝ ↦ crossoverConeGaussianAlternant T x (update y i z)) =
      fun z ↦ ∑ σ, (c σ * w σ i) * G σ i z := by
    funext z
    rw [crossoverConeGaussianAlternant_permSum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change c σ * (∏ j, G σ j (update y i z j)) = _
    rw [update_product_eq, ← mul_assoc]
  have hSpace (i : Fin k) :
      deriv (deriv fun z : ℝ ↦ crossoverConeGaussianAlternant T x (update y i z)) (y i) =
        ∑ σ, (c σ * w σ i) * d σ i := by
    rw [hForm i]
    exact deriv_twice_gaussian_sum hT (fun σ ↦ c σ * w σ i) (fun σ ↦ x (σ i)) (y i)
  convert hTimeFull using 1
  symm
  unfold crossoverConeFlatLaplacian
  simp_rw [hSpace]
  change (∑ σ, c σ * (∑ i, w σ i * (d σ i / 2))) =
    (∑ i, ∑ σ, (c σ * w σ i) * d σ i) / 2
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem deriv_crossoverConeGaussianAlternant_eq_half_laplacian {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x y : Fin k → ℝ) :
    deriv (fun t : ℝ ↦ crossoverConeGaussianAlternant t x y) T =
      crossoverConeFlatLaplacian (crossoverConeGaussianAlternant T x) y / 2 :=
  (hasDerivAt_crossoverConeGaussianAlternant_time hT x y).deriv

end NHBandPoisson
