module

public import NHBandPoisson.CrossoverCenterHermitianPositiveLocalTrace
public import NHBandPoisson.CrossoverCenterHermitianPositiveLinear
public import NHBandPoisson.CrossoverCenterAngularGaussianReference

/-! The Hermitian positive trace-log is the sum of the scalar
trace-logs of the Frobenius coordinates, with the spectator rank. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "S" => J⊕J
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "G" => ginibreFlatAugmentedSiteEdge (l+1) 0
local notation "K" => G ⊗ₖ (1:P)

set_option maxHeartbeats 12500000 in
theorem trace_crossoverCenterHermitianPositiveLocalQuadratic_frobenius
    (p x : F×F→ℝ) :
    let Q := crossoverCenterHermitianPositiveLocalQuadratic
      (crossoverCompactFrobeniusCoordinates (k+1) p) (crossoverCompactFrobeniusCoordinates (k+1) x)
    let q (a : F×F) := crossoverScalarPositiveEdgeQuadratic (p a) (x a)
    Q.toBlocks₁₁.trace=∑ a, (((q a).1/9:ℝ):ℂ) ∧
      Q.toBlocks₁₂.trace=(∑ a, (((q a).2.1/9:ℝ):ℂ)) ∧
      Q.toBlocks₂₁.trace=(∑ a, (((q a).2.1/9:ℝ):ℂ)) ∧
      Q.toBlocks₂₂.trace=∑ a, (((q a).2.2/9:ℝ):ℂ) := by
  intro Q q
  obtain ⟨h₁,h₂,h₃,h₄⟩ := trace_crossoverCenterHermitianPositiveLocalQuadratic
    (crossoverCompactFrobeniusCoordinates (k+1) p) (crossoverCompactFrobeniusCoordinates (k+1) x)
    (isHermitian_crossoverCompactFrobeniusCoordinates p) (isHermitian_crossoverCompactFrobeniusCoordinates x)
  change Q.toBlocks₁₁.trace=_ at h₁
  change Q.toBlocks₁₂.trace=_ at h₂
  change Q.toBlocks₂₁.trace=_ at h₃
  change Q.toBlocks₂₂.trace=_ at h₄
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    first | rw [h₁] | rw [h₂] | rw [h₃] | rw [h₄]
    simp only [pow_two,trace_crossoverCompactFrobeniusCoordinates_mul,Complex.ofReal_sum,Complex.ofReal_mul,
      div_eq_mul_inv,← Finset.sum_neg_distrib,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [q,crossoverScalarPositiveEdgeQuadratic]
    push_cast
    ring

set_option maxHeartbeats 15000000 in
theorem trace_ginibreCenterInverse_mul_hermitianPositiveSecond_frobenius
    (b : F×F→J→ℝ) :
    let X (i : J) := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
    let Q (i : J) := crossoverCenterHermitianPositiveLocalQuadratic (X (prev i)) (X i)
    (K⁻¹*crossoverCenterSpatialCovariancePerturbation Q).trace =
      ((k+1:ℕ):ℂ)*∑ p, (G⁻¹*crossoverCenterScalarPositiveSecond (b p)).trace := by
  intro X Q
  let q (p : F×F) (i : J) := crossoverScalarPositiveEdgeQuadratic (b p (prev i)) (b p i)
  have h (i : J) :
      (Q i).toBlocks₁₁.trace=∑ a, (((q a i).1/9:ℝ):ℂ) ∧
        (Q i).toBlocks₁₂.trace=(∑ a, (((q a i).2.1/9:ℝ):ℂ)) ∧
        (Q i).toBlocks₂₁.trace=(∑ a, (((q a i).2.1/9:ℝ):ℂ)) ∧
        (Q i).toBlocks₂₂.trace=∑ a, (((q a i).2.2/9:ℝ):ℂ) :=
    trace_crossoverCenterHermitianPositiveLocalQuadratic_frobenius
      (fun p ↦ b p (prev i)) (fun p ↦ b p i)
  have hSum (f : F×F→J→ℂ) :
      (∑ i : J,∑ p, f p i)=(∑ p,∑ i : J, f p i) := Finset.sum_comm
  have hShift (a : F×F) :
      (∑ i : J, (((q a (finRotate (l+1) i)).2.1/9:ℝ):ℂ)) =
      ∑ i : J, (((q a i).2.1/9:ℝ):ℂ) :=
    Equiv.sum_comp (finRotate (l+1)) (fun i ↦ (((q a i).2.1/9:ℝ):ℂ))
  have hShift₀ (a : F×F) :
      (∑ i : J, (((q a (finRotate (l+1) i)).1/9:ℝ):ℂ)) =
      ∑ i : J, (((q a i).1/9:ℝ):ℂ) :=
    Equiv.sum_comp (finRotate (l+1)) (fun i ↦ (((q a i).1/9:ℝ):ℂ))
  unfold crossoverCenterSpatialCovariancePerturbation
  rw [trace_ginibreCenterInverse_mul_spatialEdge]
  simp only [(h _).1,(h _).2.1,(h _).2.2.1,(h _).2.2.2]
  rw [hSum (fun a i ↦ (((q a i).1/9:ℝ):ℂ)),hSum (fun a i ↦ (((q a i).2.2/9:ℝ):ℂ)),
    hSum (fun a i ↦ (((q a i).2.1/9:ℝ):ℂ))]
  congr 1
  have hs (a : F×F) :
      (G⁻¹*crossoverCenterScalarPositiveSecond (b a)).trace =
        G⁻¹ (.inr 0) (.inr 0)*((∑ i : J, (((q a i).1/9:ℝ):ℂ))+
          ∑ i : J, (((q a i).2.2/9:ℝ):ℂ))+
        G⁻¹ (.inr 1) (.inr 0)*(∑ i : J, (((q a i).2.1/9:ℝ):ℂ))+
        G⁻¹ (.inr (-1)) (.inr 0)*(∑ i : J, (((q a i).2.1/9:ℝ):ℂ)) := by
    simp only [crossoverCenterScalarPositiveSecond,Matrix.mul_add,Matrix.trace_add,
      trace_ginibreCenterInverse_mul_scalarEdgeOffset]
    change G⁻¹ (.inr 0) (.inr 0)*(∑ i : J, ((((q a (finRotate (l+1) i)).1+(q a i).2.2)/9:ℝ):ℂ))+
      G⁻¹ (.inr 1) (.inr 0)*(∑ i : J, (((q a (finRotate (l+1) i)).2.1/9:ℝ):ℂ))+
      G⁻¹ (.inr (-1)) (.inr 0)*(∑ i : J, (((q a i).2.1/9:ℝ):ℂ)) = _
    simp only [add_div,Complex.ofReal_add,Finset.sum_add_distrib,hShift,hShift₀]
  simp only [hs,Finset.sum_add_distrib,← Finset.mul_sum]

private theorem trace_centerFrobenius_basis_mul (a b : F×F) :
    (crossoverCompactHermitianBasis (k+1) a*crossoverCompactHermitianBasis (k+1) b).trace =
      if a=b then 1 else 0 := by
  classical
  unfold crossoverCompactHermitianBasis
  rw [trace_crossoverCompactFrobeniusCoordinates_mul]
  by_cases h : a=b
  · subst b
    simp [Pi.single_apply]
  · simp [Pi.single_apply,h,Ne.symm h]

set_option maxHeartbeats 11000000 in
theorem trace_sq_ginibreCenterInverse_mul_hermitianPositiveLinear_frobenius
    (b : F×F→J→ℝ) :
    let X (i : J) := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
    ((K⁻¹*crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i))^2).trace =
      ((k+1:ℕ):ℂ)*∑ p, ((G⁻¹*crossoverCenterScalarPositiveLinear (b p))^2).trace := by
  intro X
  have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  have hL := crossoverCenterPositiveMatrixLinear_hermitian_frobenius b
  change crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i)=_ at hL
  rw [hL,(ginibreKronecker_one_det_inv G hG).2,Matrix.mul_sum,pow_two,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.trace_sum,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.trace_kronecker,Matrix.trace_one,Fintype.card_fin,trace_centerFrobenius_basis_mul,
    mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pow_two]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius
    (b : F×F→J→ℝ) :
    let X (i : J) := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
    let Q (i : J) := crossoverCenterHermitianPositiveLocalQuadratic (X (prev i)) (X i)
    crossoverEdgeTraceLogCoefficient K
      (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i))
      (crossoverCenterSpatialCovariancePerturbation Q) =
      ((k+1:ℕ):ℂ)*∑ p, crossoverEdgeTraceLogCoefficient G
        (crossoverCenterScalarPositiveLinear (b p)) (crossoverCenterScalarPositiveSecond (b p)) := by
  intro X Q
  simp only [X,Q,crossoverEdgeTraceLogCoefficient,
    trace_ginibreCenterInverse_mul_hermitianPositiveSecond_frobenius b,
    trace_sq_ginibreCenterInverse_mul_hermitianPositiveLinear_frobenius b]
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  ring

end NHBandPoisson
