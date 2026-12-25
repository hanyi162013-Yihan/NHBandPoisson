module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Vandermonde

/-! Cauchy integration factors an evaluation determinant into its
Vandermonde and a matrix bounded uniformly at colliding nodes. -/

@[expose] public noncomputable section

open Matrix Polynomial Set Metric
open scoped BigOperators Real Interval

namespace NHBandPoisson

private theorem cauchyKernel_newton_with_remainder
    (b : ℕ → ℂ) (z x : ℂ) (h : ∀ n, z-b n≠0) (hx : z-x≠0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, (x-b i)*(z-b i)⁻¹)*(z-b j)⁻¹) +
      (∏ i ∈ Finset.range n, (x-b i)*(z-b i)⁻¹)*(z-x)⁻¹ = (z-x)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ]
    conv_rhs => rw [← ih]
    let A := ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range j, (x-b i)*(z-b i)⁻¹)*(z-b j)⁻¹
    let P := ∏ i ∈ Finset.range n, (x-b i)*(z-b i)⁻¹
    change A+P*(z-b n)⁻¹ + P*((x-b n)*(z-b n)⁻¹)*(z-x)⁻¹ = A+P*(z-x)⁻¹
    have he : (z-b n)⁻¹ + ((x-b n)*(z-b n)⁻¹)*(z-x)⁻¹=(z-x)⁻¹ := by
      field_simp [h n,hx]; ring
    rw [add_assoc, mul_assoc P, ← mul_add, he]

variable {k : ℕ}
local notation "F" => Fin k

def ginibreCauchyNode (a : F → ℂ) (i : ℕ) : ℂ :=
  if h : i<k then a ⟨i,h⟩ else 0

@[simp] theorem ginibreCauchyNode_fin (a : F → ℂ) (i : F) :
    ginibreCauchyNode a i.val=a i := by simp [ginibreCauchyNode,i.isLt]

def ginibreCauchyNewtonFactor (a : F → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range (j+1), (z-ginibreCauchyNode a i)⁻¹

def ginibreCauchyNewtonValue (a : F → ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  ∏ i ∈ Finset.range j, (x-ginibreCauchyNode a i)

theorem ginibreCauchyKernel_eq_newton (a : F → ℂ) (z : ℂ) (j : F)
    (hz : ∀ i, z-ginibreCauchyNode a i≠0) :
    (z-a j)⁻¹ = ∑ l : F, ginibreCauchyNewtonValue a l.val (a j) *
      ginibreCauchyNewtonFactor a l.val z := by
  have h := cauchyKernel_newton_with_remainder (ginibreCauchyNode a) z (a j) hz
    (by simpa only [ginibreCauchyNode_fin] using hz j.val) k
  have hZ : (∏ i ∈ Finset.range k, (a j-ginibreCauchyNode a i)*(z-ginibreCauchyNode a i)⁻¹) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp)
  rw [hZ,zero_mul,add_zero] at h
  rw [← h,Fin.sum_univ_eq_sum_range
    (fun l : ℕ ↦ ginibreCauchyNewtonValue a l (a j)*ginibreCauchyNewtonFactor a l z)]
  apply Finset.sum_congr rfl
  intro l _
  rw [ginibreCauchyNewtonValue,ginibreCauchyNewtonFactor,Finset.prod_range_succ,Finset.prod_mul_distrib,
    mul_assoc]

def ginibreCauchyVandermondeCoefficients (R : ℝ) (a : F → ℂ) (f : F → ℂ → ℂ) :
    Matrix F F ℂ :=
  Matrix.of fun i j ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C((0:ℂ), R), ginibreCauchyNewtonFactor a j.val z * f i z

theorem ginibreCauchyVandermondeCoefficients_det (R r : ℝ) (a : F → ℂ) (f : F → ℂ → ℂ)
    (hr : 0≤r) (hR : r<R) (ha : ∀ i : F, ‖a i‖ ≤ r)
    (hf : ∀ i : F, DifferentiableOn ℂ (f i) (closedBall 0 R)) :
    (Matrix.of fun i j : F ↦ f i (a j)).det =
      (ginibreCauchyVandermondeCoefficients R a f).det * (Matrix.vandermonde a).det := by
  let B := ginibreCauchyVandermondeCoefficients R a f
  let N : Matrix F F ℂ := Matrix.of fun l j ↦ ginibreCauchyNewtonValue a l.val (a j)
  have hR0 : 0<R := hr.trans_lt hR
  have hNode (n : ℕ) : ‖ginibreCauchyNode a n‖≤r := by
    by_cases hn : n<k
    · simpa only [ginibreCauchyNode,dite_eq_left hn] using ha ⟨n,hn⟩
    · simpa only [ginibreCauchyNode,dite_eq_right hn,norm_zero] using hr
  have hNZ (z : ℂ) (hz : z∈sphere 0 R) (n : ℕ) :
      z-ginibreCauchyNode a n≠0 := by
    intro he
    have hn := hNode n
    rw [← sub_eq_zero.mp he] at hn
    exact (not_le_of_gt hR) ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hn)
  have hCont (i l : F) :
      ContinuousOn (fun z ↦ ginibreCauchyNewtonFactor a l.val z * f i z) (sphere 0 R) := by
    apply ContinuousOn.mul
    · apply continuousOn_finsetProd
      intro n _
      exact (continuous_id.sub continuous_const).continuousOn.inv₀ (fun z hz ↦ hNZ z hz n)
    · exact (hf i).continuousOn.mono sphere_subset_closedBall
  have hMat : Matrix.of (fun i j : F ↦ f i (a j)) = B*N := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply]
    have hj : a j∈ball 0 R := mem_ball_zero_iff.mpr ((ha j).trans_lt hR)
    have hC := ((hf i).mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hj
    rw [← hC]
    have he : (∮ z in C((0:ℂ), R), (z-a j)⁻¹ • f i z) =
        ∮ z in C((0:ℂ), R), ∑ l : F,
          ginibreCauchyNewtonValue a l.val (a j) * (ginibreCauchyNewtonFactor a l.val z * f i z) := by
      apply circleIntegral.integral_congr hR0.le
      intro z hz
      change (z-a j)⁻¹ * f i z = _
      rw [ginibreCauchyKernel_eq_newton a z j (hNZ z hz),Finset.sum_mul]
      simp only [mul_assoc]
    let g (l : F) (z : ℂ) :=
      ginibreCauchyNewtonValue a l.val (a j) * (ginibreCauchyNewtonFactor a l.val z * f i z)
    have hS := circleIntegral.integral_fun_sum (s:=Finset.univ) (f:=g) (fun l _ ↦
      (continuousOn_const.mul (hCont i l)).circleIntegrable hR0.le)
    rw [he]
    change (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0:ℂ),R),∑ l : F,g l z) = _
    rw [hS]
    simp only [g,circleIntegral.integral_const_mul,smul_eq_mul,Finset.mul_sum,B,N,
      ginibreCauchyVandermondeCoefficients,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro l _
    ac_rfl
  have hN : N.det=(Matrix.vandermonde a).det := by
    let p (l : F) : ℂ[X] := ∏ i ∈ Finset.range l.val, (X-C (ginibreCauchyNode a i))
    have hpD (l : F) : (p l).natDegree=l.val := by simp [p]
    have hpM (l : F) : (p l).Monic :=
      monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
    rw [← Matrix.det_transpose N,Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde a p hpD hpM]
    congr 1
    ext i j
    simp [N,p,ginibreCauchyNewtonValue,eval_prod]
  rw [hMat,Matrix.det_mul,hN]

theorem norm_ginibreCauchyVandermondeCoefficients_entry_le
    (R r C : ℝ) (a : F → ℂ) (f : F → ℂ → ℂ) (i j : F)
    (hr : 0≤r) (hR : r<R) (ha : ∀ n : F, ‖a n‖≤r)
    (hf : ∀ z ∈ sphere 0 R, ‖f i z‖≤C) :
    ‖ginibreCauchyVandermondeCoefficients R a f i j‖ ≤ R*((R-r)⁻¹^(j.val+1)*C) := by
  change ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
    (∮ z in C((0:ℂ),R),ginibreCauchyNewtonFactor a j.val z * f i z)‖ ≤ _
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (hr.trans hR.le)
  intro z hz
  have hNode (n : ℕ) : ‖ginibreCauchyNode a n‖≤r := by
    by_cases hn : n<k
    · simpa only [ginibreCauchyNode,dite_eq_left hn] using ha ⟨n,hn⟩
    · simpa only [ginibreCauchyNode,dite_eq_right hn,norm_zero] using hr
  have hInv (n : ℕ) : ‖(z-ginibreCauchyNode a n)⁻¹‖≤(R-r)⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ (sub_pos.mpr hR)
    have hn := norm_sub_norm_le z (ginibreCauchyNode a n)
    rw [mem_sphere_zero_iff_norm.mp hz] at hn
    exact (sub_le_sub_left (hNode n) _).trans hn
  have hProd : ‖ginibreCauchyNewtonFactor a j.val z‖ ≤ (R-r)⁻¹^(j.val+1) := by
    rw [ginibreCauchyNewtonFactor,norm_prod]
    calc
      _ ≤ ∏ _ ∈ Finset.range (j.val+1),(R-r)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun n _ ↦ hInv n)
      _ = _ := by simp
  rw [norm_mul]
  exact mul_le_mul hProd (hf z hz) (norm_nonneg _) (by positivity)

theorem ginibreCauchyVandermondeCoefficients_add
    (R r : ℝ) (a : F → ℂ) (f g : F → ℂ → ℂ)
    (hr : 0≤r) (hR : r<R) (ha : ∀ n : F, ‖a n‖≤r)
    (hf : ∀ i : F, ContinuousOn (f i) (sphere 0 R))
    (hg : ∀ i : F, ContinuousOn (g i) (sphere 0 R)) :
    ginibreCauchyVandermondeCoefficients R a (fun i z ↦ f i z+g i z) =
      ginibreCauchyVandermondeCoefficients R a f + ginibreCauchyVandermondeCoefficients R a g := by
  have hR0 := hr.trans hR.le
  ext i j
  let K := ginibreCauchyNewtonFactor a j.val
  have hK : ContinuousOn K (sphere 0 R) := by
    apply continuousOn_finsetProd
    intro n _
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro z hz he
    have hNode : ‖ginibreCauchyNode a n‖≤r := by
      by_cases hn : n<k
      · simpa only [ginibreCauchyNode,dite_eq_left hn] using ha ⟨n,hn⟩
      · simpa only [ginibreCauchyNode,dite_eq_right hn,norm_zero] using hr
    change z-ginibreCauchyNode a n=0 at he
    rw [← sub_eq_zero.mp he] at hNode
    exact (not_le_of_gt hR) ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hNode)
  have hfK : CircleIntegrable (fun z ↦ K z*f i z) 0 R := (hK.mul (hf i)).circleIntegrable hR0
  have hgK : CircleIntegrable (fun z ↦ K z*g i z) 0 R := (hK.mul (hg i)).circleIntegrable hR0
  change (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ z in C((0:ℂ),R),K z*(f i z+g i z)) =
    (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ z in C((0:ℂ),R),K z*f i z) +
      (2*Real.pi*Complex.I:ℂ)⁻¹ • (∮ z in C((0:ℂ),R),K z*g i z)
  simp only [mul_add]
  rw [circleIntegral.integral_add hfK hgK,smul_add]

end NHBandPoisson
