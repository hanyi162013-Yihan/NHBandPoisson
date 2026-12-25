module

public import NHBandPoisson.CrossoverArcEulerTransfer
public import NHBandPoisson.CrossoverScalarAngularProduct

/-! The finite transfer determinant tends to one with the quadratic
one-step error summed over the mesh. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_crossoverArcEulerTransfer_det_sub_one_le (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ)
    {B : ℝ} (hB : 0≤B) (hp : ∀ j<n,‖p j‖≤B) (hq : ∀ j<n,‖q j‖≤B) :
    ‖(crossoverArcEulerTransfer r s δ p q n).det-1‖≤
      Real.exp ((n:ℝ)*(‖δ‖^2*‖r*s‖*B^2))-1 := by
  rw [det_crossoverArcEulerTransfer]
  refine (norm_crossoverComplex_prod_sub_one_le_exp (Finset.range n) _).trans ?_
  apply sub_le_sub_right (Real.exp_le_exp.mpr _) _
  have h (j : ℕ) (hj : j∈Finset.range n) :
      ‖1-δ^2*r*s*p j*q j-1‖≤‖δ‖^2*‖r*s‖*B^2 := by
    rw [show 1-δ^2*r*s*p j*q j-1= -(δ^2*(r*s)*(p j*q j)) by ring, norm_neg, norm_mul,
      norm_mul (p j),pow_two B]
    simp only [norm_mul,norm_pow]
    gcongr
    · exact hp _ (Finset.mem_range.mp hj)
    · exact hq _ (Finset.mem_range.mp hj)
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

theorem tendsto_crossoverArcEulerTransfer_det (r s : ℂ) (p q : ℕ→ℕ→ℂ)
    {B : ℝ} (hB : 0≤B) (hp : ∀ n j, j<n+1 → ‖p n j‖≤B) (hq : ∀ n j, j<n+1 → ‖q n j‖≤B) :
    Tendsto (fun n : ℕ ↦
      (crossoverArcEulerTransfer r s ((1/(n+1):ℝ):ℂ) (p n) (q n) (n+1)).det) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖r*s‖*B^2)).rexp.sub_const 1
  simp only [zero_mul,Real.exp_zero,sub_self] at h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ h
  intro n
  have hEst := norm_crossoverArcEulerTransfer_det_sub_one_le r s ((1/(n+1):ℝ):ℂ) (p n) (q n) (n+1)
    hB (hp n) (hq n)
  have hscale : ((n+1:ℕ):ℝ)*(‖((1/(n+1):ℝ):ℂ)‖^2*‖r*s‖*B^2) =
      (1/(n+1):ℝ)*(‖r*s‖*B^2) := by
    rw [Nat.cast_succ,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp
  rwa [hscale] at hEst

end NHBandPoisson
