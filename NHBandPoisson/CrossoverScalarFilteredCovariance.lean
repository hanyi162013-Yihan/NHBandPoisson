module

public import NHBandPoisson.CrossoverPinnedScalarQuarticGaussian
public import NHBandPoisson.CrossoverScalarQuarticMean

/-! The variance and adjacent covariance of the cyclic filter
are the two scalar coefficient sums that enter its quartic mean. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ProbabilityTheory RealInnerProductSpace

namespace NHBandPoisson

def crossoverScalarFilterVariance (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j : Fin n, (w j.val)^2

def crossoverScalarFilterAdjacentCovariance (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j : Fin n, w j.val * w ((finRotate n j).val)

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def crossoverScalarFilterDual (w : ℕ → ℝ) (i : Fin n) : E →L[ℝ] ℝ :=
  let : NeZero n := i.neZero
  innerSL ℝ (toLp 2 (fun j : Fin n ↦ w (i-j).val))

theorem crossoverScalarFilterDual_apply (w : ℕ → ℝ) (i : Fin n) (x : E) :
    crossoverScalarFilterDual w i x =
      crossoverFilteredInnovation (finRotate n).symm (Finset.range n) w (ofLp x) i := by
  let : NeZero n := i.neZero
  let e : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans (Equiv.addLeft i)
  have he (j : Fin n) : e j=i-j := by simp [e,sub_eq_add_neg]
  have he₁ (j : Fin n) : i-(e j)=j := by rw [he]; abel
  unfold crossoverScalarFilterDual crossoverFilteredInnovation
  simp only [innerSL_apply_apply,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]
  change (∑ j : Fin n, w (i-j).val*x j) =
    ∑ j ∈ Finset.range n, w j*x (((finRotate n).symm^j) i)
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ w j*x (((finRotate n).symm^j) i))]
  have hShift : (∑ j : Fin n, w (i-j).val*x j) =
      ∑ j : Fin n, w (i-(e j)).val*x (e j) := (Equiv.sum_comp e _).symm
  rw [hShift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he₁,he,finRotate_symm_pow_apply_sub_cast]
  rw [show Fin.ofNat n j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]

theorem integral_crossoverScalarFilterDual (w : ℕ → ℝ) (i : Fin n) :
    (∫ x, crossoverScalarFilterDual w i x ∂stdGaussian E)=0 := by
  let Z := crossoverScalarFilterDual w i
  calc
    _ = Z (∫ x, x ∂stdGaussian E) := Z.integral_comp_id_comm IsGaussian.integrable_id
    _ = 0 := by rw [integral_id_stdGaussian,map_zero]

theorem crossoverScalarFilterDual_covariance (w : ℕ → ℝ) (i k : Fin n) :
    covariance (crossoverScalarFilterDual w i) (crossoverScalarFilterDual w k) (stdGaussian E) =
      let : NeZero n := i.neZero
      ∑ j : Fin n, w (i-j).val*w (k-j).val := by
  let : NeZero n := i.neZero
  unfold crossoverScalarFilterDual
  let u : E := toLp 2 (fun j : Fin n ↦ w (i-j).val)
  let v : E := toLp 2 (fun j : Fin n ↦ w (k-j).val)
  change covariance (fun x ↦ ⟪u,x⟫) (fun x ↦ ⟪v,x⟫) (stdGaussian E) = _
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,innerSL_apply_apply,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply',RCLike.conj_to_real,PiLp.toLp_apply,u,v,mul_comm]

theorem variance_crossoverScalarFilterDual (w : ℕ → ℝ) (i : Fin n) :
    variance (crossoverScalarFilterDual w i) (stdGaussian E)=crossoverScalarFilterVariance n w := by
  let : NeZero n := i.neZero
  let e : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans (Equiv.addLeft i)
  rw [← covariance_self (crossoverScalarFilterDual w i).continuous.measurable.aemeasurable,
    crossoverScalarFilterDual_covariance]
  change (∑ j : Fin n, w (i-j).val*w (i-j).val)=_
  simp only [← pow_two]
  have he (j : Fin n) : e j=i-j := by simp [e,sub_eq_add_neg]
  unfold crossoverScalarFilterVariance
  rw [← Equiv.sum_comp e (fun j : Fin n ↦ (w j.val)^2)]
  simp only [he]

theorem covariance_crossoverScalarFilterDual_adjacent (w : ℕ → ℝ) (i : Fin n) :
    covariance (crossoverScalarFilterDual w ((finRotate n).symm i)) (crossoverScalarFilterDual w i)
      (stdGaussian E) = crossoverScalarFilterAdjacentCovariance n w := by
  let : NeZero n := i.neZero
  let e : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans (Equiv.addLeft ((finRotate n).symm i))
  rw [crossoverScalarFilterDual_covariance]
  change (∑ j : Fin n, w (((finRotate n).symm i)-j).val*w (i-j).val)=_
  have he (j : Fin n) : finRotate n (e j)=i-j := by
    change finRotate n ((finRotate n).symm i + -j)=i-j
    rw [finRotate_apply,finRotate_symm_apply]
    abel
  unfold crossoverScalarFilterAdjacentCovariance
  calc
    _ = ∑ j : Fin n, w (e j).val*w (finRotate n (e j)).val := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [he]
      change w (((finRotate n).symm i)-j).val*w (i-j).val =
        w (((finRotate n).symm i)+ -j).val*w (i-j).val
      rw [sub_eq_add_neg ((finRotate n).symm i)]
    _ = _ := Equiv.sum_comp e (fun j : Fin n ↦ w j.val*w (finRotate n j).val)

theorem crossoverScalarQuarticReferenceMean_formula (w : ℕ → ℝ) (q : ℝ) (i : Fin n) :
    crossoverScalarQuarticReferenceMean (finRotate n).symm (Finset.range n) w q i =
      crossoverScalarQuarticGaussianMean q (crossoverScalarFilterVariance n w)
        (crossoverScalarFilterAdjacentCovariance n w) := by
  let e := (finRotate n).symm
  let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let f (x : Fin n → ℝ) := crossoverFilteredInnovation e (Finset.range n) w x
  have hMean : (∫ x, crossoverScalarActionQuartic q (f x (e i)) (f x i) ∂μ) =
      crossoverScalarQuarticReferenceMean e (Finset.range n) w q i := by
    simp_rw [crossoverScalarActionQuartic_eq_lag_polynomial]
    have hI (k : Fin 5) : Integrable (fun x : Fin n → ℝ ↦ ∏ j,
        f x ((e^(crossoverScalarQuarticLags k j)) i)) μ :=
      integrable_crossoverFilteredMonomial e (Finset.range n) w (crossoverScalarQuarticLags k) i
    rw [integral_finsetSum (μ := μ) _ (fun k _ ↦ (hI k).const_mul _)]
    simp only [integral_const_mul,f,crossoverScalarQuarticReferenceMean]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (crossoverScalarQuarticCoefficients q k*·)
      (integral_crossoverFilteredMonomial_eq_mean e (Finset.range n) w (crossoverScalarQuarticLags k) i)
  let F (x : E) := crossoverScalarActionQuartic q
    (crossoverScalarFilterDual w (e i) x) (crossoverScalarFilterDual w i x)
  have hMap : (∫ x, F x ∂stdGaussian E) = ∫ x : Fin n → ℝ, F (toLp 2 x) ∂μ := by
    rw [← map_pi_eq_stdGaussian]
    exact integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      (by unfold F crossoverScalarActionQuartic; fun_prop : Continuous F).aestronglyMeasurable
  have h := integral_crossoverScalarActionQuartic_of_gaussian_pair (stdGaussian E)
    (crossoverScalarFilterDual w (e i)) (crossoverScalarFilterDual w i)
    (integral_crossoverScalarFilterDual w (e i)) (integral_crossoverScalarFilterDual w i)
    (crossoverScalarFilterVariance n w)
    (variance_crossoverScalarFilterDual w (e i)) (variance_crossoverScalarFilterDual w i) q
  change (∫ x, F x ∂stdGaussian E)=_ at h
  rw [hMap,covariance_crossoverScalarFilterDual_adjacent w i] at h
  simpa only [F,crossoverScalarFilterDual_apply,ofLp_toLp,hMean,f,e] using h

end NHBandPoisson
