module

public import NHBandPoisson.GinibreAffineMatrixControl

/-! Uniform second-order matrix expansions in the operator norm.
The product and inverse rules retain a cubic remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ

structure GinibreQuadraticMatrixControl (r C : ℝ) (value flat linear quadratic : M) : Prop where
  constant_nonneg : 0≤C
  norm_flat_le : ‖flat‖≤C
  norm_linear_le : ‖linear‖≤C*r
  norm_quadratic_le : ‖quadratic‖≤C*r^2
  norm_remainder_le : ‖value-flat-linear-quadratic‖≤C*r^3

namespace GinibreQuadraticMatrixControl

variable {r C D : ℝ} {x x₀ x₁ x₂ y y₀ y₁ y₂ : Matrix F F ℂ}

theorem const (r : ℝ) (hr : 0≤r) (X : M) : GinibreQuadraticMatrixControl r ‖X‖ X X 0 0 := by
  refine ⟨norm_nonneg _,le_rfl,?_,?_,?_⟩ <;> simp <;> positivity

theorem weaken (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂) (hr : 0≤r) (hCD : C≤D) :
    GinibreQuadraticMatrixControl r D x x₀ x₁ x₂ :=
  ⟨h.constant_nonneg.trans hCD,h.norm_flat_le.trans hCD,
    h.norm_linear_le.trans (by gcongr),h.norm_quadratic_le.trans (by gcongr),h.norm_remainder_le.trans (by gcongr)⟩

theorem add (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂)
    (h' : GinibreQuadraticMatrixControl r D y y₀ y₁ y₂) :
    GinibreQuadraticMatrixControl r (C+D) (x+y) (x₀+y₀) (x₁+y₁) (x₂+y₂) := by
  refine ⟨add_nonneg h.constant_nonneg h'.constant_nonneg,
    (norm_add_le _ _).trans (add_le_add h.norm_flat_le h'.norm_flat_le),?_,?_,?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.norm_linear_le h'.norm_linear_le)
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.norm_quadratic_le h'.norm_quadratic_le)
  · rw [add_mul,show x+y-(x₀+y₀)-(x₁+y₁)-(x₂+y₂)=(x-x₀-x₁-x₂)+(y-y₀-y₁-y₂) by abel]
    exact (norm_add_le _ _).trans (add_le_add h.norm_remainder_le h'.norm_remainder_le)

theorem smul (a : ℂ) (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂) :
    GinibreQuadraticMatrixControl r (‖a‖*C) (a • x) (a • x₀) (a • x₁) (a • x₂) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.constant_nonneg,?_,?_,?_,?_⟩
  · rw [norm_smul]
    gcongr
    exact h.norm_flat_le
  · rw [norm_smul,mul_assoc]
    gcongr
    exact h.norm_linear_le
  · rw [norm_smul,mul_assoc]
    gcongr
    exact h.norm_quadratic_le
  · rw [← smul_sub,← smul_sub,← smul_sub,norm_smul,mul_assoc]
    gcongr
    exact h.norm_remainder_le

theorem sub (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂)
    (h' : GinibreQuadraticMatrixControl r D y y₀ y₁ y₂) :
    GinibreQuadraticMatrixControl r (C+D) (x-y) (x₀-y₀) (x₁-y₁) (x₂-y₂) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] using h.add (h'.smul (-1))

theorem conjTranspose (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂) :
    GinibreQuadraticMatrixControl r C xᴴ x₀ᴴ x₁ᴴ x₂ᴴ := by
  refine ⟨h.constant_nonneg,?_,?_,?_,?_⟩
  · simpa only [Matrix.l2_opNorm_conjTranspose] using h.norm_flat_le
  · simpa only [Matrix.l2_opNorm_conjTranspose] using h.norm_linear_le
  · simpa only [Matrix.l2_opNorm_conjTranspose] using h.norm_quadratic_le
  · rw [← Matrix.conjTranspose_sub,← Matrix.conjTranspose_sub,← Matrix.conjTranspose_sub,
      Matrix.l2_opNorm_conjTranspose]
    exact h.norm_remainder_le

theorem norm_value_le (h : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂) (hr : 0≤r) (h1 : r≤1) : ‖x‖≤4*C := by
  have h₂ : r^2≤1 := pow_le_one₀ hr h1
  have h₃ : r^3≤1 := pow_le_one₀ hr h1
  rw [show x=(x-x₀-x₁-x₂)+(x₀+x₁+x₂) by abel]
  calc
    _ ≤ ‖x-x₀-x₁-x₂‖+(‖x₀‖+‖x₁‖+‖x₂‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C*r^3+(C+C*r+C*r^2) := add_le_add h.norm_remainder_le
      (add_le_add (add_le_add h.norm_flat_le h.norm_linear_le) h.norm_quadratic_le)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 h.constant_nonneg,
        mul_le_mul_of_nonneg_left h₂ h.constant_nonneg,mul_le_mul_of_nonneg_left h₃ h.constant_nonneg]

set_option maxHeartbeats 7500000 in
theorem mul (hx : GinibreQuadraticMatrixControl r C x x₀ x₁ x₂)
    (hy : GinibreQuadraticMatrixControl r D y y₀ y₁ y₂) (hr : 0≤r) (h1 : r≤1) :
    GinibreQuadraticMatrixControl r (10*C*D) (x*y) (x₀*y₀) (x₀*y₁+x₁*y₀)
      (x₀*y₂+x₁*y₁+x₂*y₀) := by
  have hC := hx.constant_nonneg
  have hD := hy.constant_nonneg
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · exact (norm_mul_le _ _).trans ((mul_le_mul hx.norm_flat_le hy.norm_flat_le (norm_nonneg _) hC).trans
      (by nlinarith only [mul_nonneg hC hD]))
  · calc
      _ ≤ ‖x₀‖*‖y₁‖+‖x₁‖*‖y₀‖ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ C*(D*r)+(C*r)*D := by gcongr; exacts [hx.norm_flat_le,hy.norm_linear_le,hx.norm_linear_le,hy.norm_flat_le]
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC hD) hr]
  · calc
      _ ≤ ‖x₀‖*‖y₂‖+‖x₁‖*‖y₁‖+‖x₂‖*‖y₀‖ := (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ C*(D*r^2)+(C*r)*(D*r)+(C*r^2)*D := by
        gcongr
        exacts [hx.norm_flat_le,hy.norm_quadratic_le,hx.norm_linear_le,hy.norm_linear_le,hx.norm_quadratic_le,hy.norm_flat_le]
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC hD) (sq_nonneg r)]
  · let p := x₀+x₁+x₂
    let δx := x-x₀-x₁-x₂
    let δy := y-y₀-y₁-y₂
    have hp : ‖p‖≤3*C := by
      change ‖x₀+x₁+x₂‖≤3*C
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hx.norm_flat_le hx.norm_linear_le)) hx.norm_quadratic_le) |>.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left h1 hC,mul_le_mul_of_nonneg_left (pow_le_one₀ hr h1 (n:=2)) hC]
    rw [show x*y-x₀*y₀-(x₀*y₁+x₁*y₀)-(x₀*y₂+x₁*y₁+x₂*y₀)=
      δx*y+p*δy+x₁*y₂+x₂*y₁+x₂*y₂ by unfold δx δy p; noncomm_ring]
    calc
      _ ≤ ‖δx‖*‖y‖+‖p‖*‖δy‖+‖x₁‖*‖y₂‖+‖x₂‖*‖y₁‖+‖x₂‖*‖y₂‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ (C*r^3)*(4*D)+(3*C)*(D*r^3)+(C*r)*(D*r^2)+(C*r^2)*(D*r)+(C*r^2)*(D*r^2) := by
        gcongr
        all_goals first | exact hx.norm_remainder_le | exact hy.norm_value_le hr h1 |
          exact hy.norm_remainder_le | exact hx.norm_linear_le | exact hy.norm_quadratic_le |
          exact hx.norm_quadratic_le | exact hy.norm_linear_le
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC hD) (pow_nonneg hr 3)) (sub_nonneg.mpr h1)]

set_option maxHeartbeats 9000000 in
theorem inv_one [Nonempty F] (h : GinibreQuadraticMatrixControl r C x (1:M) x₁ x₂)
    (hr : 0≤r) (h1 : r≤1) (hSmall : 3*C*r≤1/2) :
    GinibreQuadraticMatrixControl r (1+C+9*C^2+54*C^3) x⁻¹ 1 (-x₁) (x₁^2-x₂) := by
  let E := x-1
  have hC := h.constant_nonneg
  have h₂ : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr h1)]
  have h₃ : r^3≤r^2 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h1)]
  have hR : ‖E-x₁-x₂‖≤C*r^3 := h.norm_remainder_le
  have hD : ‖E-x₁‖≤2*C*r^2 := by
    rw [show E-x₁=(E-x₁-x₂)+x₂ by abel]
    refine (norm_add_le _ _).trans ((add_le_add hR h.norm_quadratic_le).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hC]
  have hE : ‖E‖≤3*C*r := by
    rw [show E=(E-x₁)+x₁ by abel]
    refine (norm_add_le _ _).trans ((add_le_add hD h.norm_linear_le).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hC]
  have hInvOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
  have hInv := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) x (by simp)
    (show (1/2:ℝ)<1 by norm_num) (by simpa only [hInvOne,norm_one,one_mul] using hE.trans hSmall)
  have hNorm : ‖x⁻¹‖≤2 := by
    simpa only [hInvOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using hInv.2
  have hMult : x*(1-E+E^2)=1+E^3 := by unfold E; noncomm_ring
  have hLeft := congrArg (fun U : M ↦ x⁻¹*U) hMult
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hInv.1,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one] at hLeft
  have hAlg : x⁻¹-1-(-x₁)-(x₁^2-x₂)=
      -(x⁻¹*E^3)-(E-x₁-x₂)+((E-x₁)*E+x₁*(E-x₁)) := by
    rw [show -(x⁻¹*E^3)=x⁻¹-(1-E+E^2) by rw [hLeft]; abel]
    noncomm_ring
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · rw [norm_one]
    nlinarith only [hC,sq_nonneg C,pow_nonneg hC 3]
  · rw [norm_neg]
    refine h.norm_linear_le.trans ?_
    nlinarith only [hr,mul_nonneg (sq_nonneg C) hr,mul_nonneg (pow_nonneg hC 3) hr]
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) h.norm_linear_le 2)) h.norm_quadratic_le) |>.trans ?_
    nlinarith only [sq_nonneg r,mul_nonneg (sq_nonneg C) (sq_nonneg r),
      mul_nonneg (pow_nonneg hC 3) (sq_nonneg r)]
  · rw [hAlg]
    have hp : ‖E^3‖≤(3*C*r)^3 := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hE 3)
    calc
      _ ≤ ‖x⁻¹‖*‖E^3‖+‖E-x₁-x₂‖+(‖E-x₁‖*‖E‖+‖x₁‖*‖E-x₁‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add (norm_mul_le _ _) le_rfl)
        · exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2*(3*C*r)^3+C*r^3+((2*C*r^2)*(3*C*r)+(C*r)*(2*C*r^2)) := by
        gcongr
        exact h.norm_linear_le
      _ ≤ _ := by nlinarith only [pow_nonneg hr 3,mul_nonneg (sq_nonneg C) (pow_nonneg hr 3)]

end GinibreQuadraticMatrixControl

end NHBandPoisson
