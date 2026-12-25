module

public import NHBandPoisson.GinibreAngularLinearFilter
public import NHBandPoisson.GinibreAngularMixedCubicBounds

/-! Sparse changes to the inputs affect the filtered compact cubic
through their total norm, uniformly in the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype J] in
theorem ginibreCyclicLinearFilterInverse_sub (p : J→J) (a b : ℝ) (L : ℕ)
    (x y : J→E) (i : J) :
    ginibreCyclicLinearFilterInverse p a b L x i-ginibreCyclicLinearFilterInverse p a b L y i =
      ginibreCyclicLinearFilterInverse p a b L (fun j ↦ x j-y j) i := by
  simp only [ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum,← smul_sub,
    ← Finset.sum_sub_distrib]

def crossoverCompactInverseFilterAbsSum (a b : ℝ) (L : ℕ) : ℝ :=
  |(b*(1-(-a/b)^L))⁻¹| * (∑ j∈Finset.range L,|-a/b|^j)

theorem crossoverCompactInverseFilterAbsSum_nonneg (a b : ℝ) (L : ℕ) :
    0≤crossoverCompactInverseFilterAbsSum a b L := by
  unfold crossoverCompactInverseFilterAbsSum
  positivity

theorem sum_norm_ginibreCyclicLinearFilterInverse_le (p : J≃J)
    (a b : ℝ) (L : ℕ) (u : J→E) :
    (∑ i,‖ginibreCyclicLinearFilterInverse p a b L u i‖)≤
      crossoverCompactInverseFilterAbsSum a b L*(∑ i,‖u i‖) := by
  let r := -a/b
  let d := |(b*(1-r^L))⁻¹|
  have hSum (m : ℕ) : (∑ i,‖u ((p: J→J)^[m] i)‖)=∑ i,‖u i‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply]
      exact (p.sum_comp (fun i ↦ ‖u ((p:J→J)^[m] i)‖)).trans ih
  calc
    _ ≤ ∑ i,d*∑ j∈Finset.range L,|r|^j*‖u ((p:J→J)^[j] i)‖ := by
      apply Finset.sum_le_sum
      exact fun i _ ↦ norm_ginibreCyclicLinearFilterInverse_le p a b L u i
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [← Finset.mul_sum,hSum,← Finset.sum_mul]
      change d*((∑ j∈Finset.range L,|r|^j)*(∑ i,‖u i‖))=_
      rw [← mul_assoc]
      rfl

omit [Fintype J] in
theorem norm_ginibreCyclicLinearFilterInverse_le_max (p : J→J) (a b : ℝ)
    (L : ℕ) (u : J→E) {R : ℝ} (hR : ∀ i,‖u i‖≤R) (i : J) :
    ‖ginibreCyclicLinearFilterInverse p a b L u i‖≤crossoverCompactInverseFilterAbsSum a b L*R := by
  refine (norm_ginibreCyclicLinearFilterInverse_le p a b L u i).trans ?_
  dsimp only [crossoverCompactInverseFilterAbsSum]
  rw [mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (hR _) (by positivity)

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 4600000 in
theorem abs_sum_ginibreAngularLogCubic_sub_filtered_le (p : J≃J) (a b q : ℝ)
    (L : ℕ) (x y : J→M) {R : ℝ}
    (hx : ∀ i,‖x i‖≤R) (hy : ∀ i,‖y i‖≤R) :
    let d := crossoverCompactInverseFilterAbsSum a b L
    let X := ginibreCyclicLinearFilterInverse p a b L x
    let Y := ginibreCyclicLinearFilterInverse p a b L y
    |(∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im)-
      ∑ i,(ginibreAngularLogCubic q (Y (p i)) (Y i)).im| ≤
        (2*(k:ℝ)/9)*d^3*R^2*∑ i,‖x i-y i‖ := by
  intro d X Y
  let P (i : J) := ginibreAngularMixedCubic (X (p i)) (X i)
  let Q (i : J) := ginibreAngularMixedCubic (Y (p i)) (Y i)
  have hN (u : J→M) :
      (∑ i,(ginibreAngularLogCubic q (u (p i)) (u i)).im) =
        ((∑ i,ginibreAngularMixedCubic (u (p i)) (u i)).re)/54 := by
    rw [← Complex.im_sum,sum_ginibreAngularLogCubic_eq_mixed]
    rw [show Complex.I/54=Complex.I*((1/54:ℝ):ℂ) by push_cast; ring,
      mul_assoc,Complex.I_mul_im,Complex.re_ofReal_mul]
    ring
  have hX (i : J) : ‖X i‖≤d*R := norm_ginibreCyclicLinearFilterInverse_le_max p a b L x hx i
  have hY (i : J) : ‖Y i‖≤d*R := norm_ginibreCyclicLinearFilterInverse_le_max p a b L y hy i
  have hP (i : J) : ‖P i-Q i‖≤
      (6*(k:ℝ)*(d*R)^2)*(‖X (p i)-Y (p i)‖+‖X i-Y i‖) :=
    norm_ginibreAngularMixedCubic_sub_le _ _ _ _ (hX _) (hX i) (hY _) (hY i)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hQ : (∑ i,‖X i-Y i‖)≤d*∑ i,‖x i-y i‖ := by
    change (∑ i,‖ginibreCyclicLinearFilterInverse p a b L x i-
      ginibreCyclicLinearFilterInverse p a b L y i‖)≤_
    simp_rw [ginibreCyclicLinearFilterInverse_sub]
    exact sum_norm_ginibreCyclicLinearFilterInverse_le p a b L (fun j ↦ x j-y j)
  rw [hN,hN]
  change |((∑ i,P i).re)/54-((∑ i,Q i).re)/54|≤_
  rw [← sub_div,← Complex.sub_re,← Finset.sum_sub_distrib,abs_div,
    show |(54:ℝ)|=54 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<54)).mpr
  calc
    _ ≤ ∑ i,‖P i-Q i‖ :=
      (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ ∑ i,(6*(k:ℝ)*(d*R)^2)*(‖X (p i)-Y (p i)‖+‖X i-Y i‖) :=
      Finset.sum_le_sum fun i _ ↦ hP i
    _ = (12*(k:ℝ)*(d*R)^2)*(∑ i,‖X i-Y i‖) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,p.sum_comp (fun i ↦ ‖X i-Y i‖)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring)

end NHBandPoisson
