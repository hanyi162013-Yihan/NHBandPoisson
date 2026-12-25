module

public import NHBandPoisson.GinibreL2InversePerturbation

/-! First-order matrix calculations with uniform operator-norm remainders. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ

/-- An affine approximation with a bounded linear term and a quadratic remainder. -/
structure GinibreAffineMatrixControl (r C : ℝ) (value flat linear : M) : Prop where
  constant_nonneg : 0≤C
  norm_linear_le : ‖linear‖≤C*r
  norm_remainder_le : ‖value-flat-linear‖≤C*r^2

namespace GinibreAffineMatrixControl

variable {r C D : ℝ} {x x₀ x₁ y y₀ y₁ : Matrix F F ℂ}

theorem const (x : M) (r : ℝ) : GinibreAffineMatrixControl r 0 x x 0 := by
  constructor <;> simp

theorem perturbation (x₀ x₁ : M) (h : ‖x₁‖≤r) :
    GinibreAffineMatrixControl r 1 (x₀+x₁) x₀ x₁ := by
  exact ⟨zero_le_one,by simpa using h,by simpa using sq_nonneg r⟩

theorem weaken (h : GinibreAffineMatrixControl r C x x₀ x₁) (hr : 0≤r) (hCD : C≤D) :
    GinibreAffineMatrixControl r D x x₀ x₁ :=
  ⟨h.constant_nonneg.trans hCD,h.norm_linear_le.trans (by gcongr),h.norm_remainder_le.trans (by gcongr)⟩

theorem add (hx : GinibreAffineMatrixControl r C x x₀ x₁) (hy : GinibreAffineMatrixControl r D y y₀ y₁) :
    GinibreAffineMatrixControl r (C+D) (x+y) (x₀+y₀) (x₁+y₁) := by
  refine ⟨add_nonneg hx.constant_nonneg hy.constant_nonneg,?_,?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx.norm_linear_le hy.norm_linear_le)
  · rw [show x+y-(x₀+y₀)-(x₁+y₁)=(x-x₀-x₁)+(y-y₀-y₁) by abel,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx.norm_remainder_le hy.norm_remainder_le)

theorem neg (h : GinibreAffineMatrixControl r C x x₀ x₁) : GinibreAffineMatrixControl r C (-x) (-x₀) (-x₁) := by
  refine ⟨h.constant_nonneg,by simpa only [norm_neg] using h.norm_linear_le,?_⟩
  rw [show -x - -x₀ - -x₁=-(x-x₀-x₁) by abel,norm_neg]
  exact h.norm_remainder_le

theorem sub (hx : GinibreAffineMatrixControl r C x x₀ x₁) (hy : GinibreAffineMatrixControl r D y y₀ y₁) :
    GinibreAffineMatrixControl r (C+D) (x-y) (x₀-y₀) (x₁-y₁) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem smul (a : ℂ) (h : GinibreAffineMatrixControl r C x x₀ x₁) :
    GinibreAffineMatrixControl r (‖a‖*C) (a • x) (a • x₀) (a • x₁) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.constant_nonneg,?_,?_⟩
  · rw [norm_smul,mul_assoc]
    gcongr
    exact h.norm_linear_le
  · rw [← smul_sub,← smul_sub,norm_smul,mul_assoc]
    gcongr
    exact h.norm_remainder_le

theorem conjTranspose (h : GinibreAffineMatrixControl r C x x₀ x₁) :
    GinibreAffineMatrixControl r C xᴴ x₀ᴴ x₁ᴴ := by
  refine ⟨h.constant_nonneg,by simpa only [Matrix.l2_opNorm_conjTranspose] using h.norm_linear_le,?_⟩
  rw [← Matrix.conjTranspose_sub,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  exact h.norm_remainder_le

theorem norm_deviation_le (h : GinibreAffineMatrixControl r C x x₀ x₁) (hr : 0≤r) (h1 : r≤1) :
    ‖x-x₀‖≤2*C*r := by
  have hC := h.constant_nonneg
  have hpow : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr h1)]
  rw [show x-x₀=(x-x₀-x₁)+x₁ by abel]
  exact (norm_add_le _ _).trans ((add_le_add h.norm_remainder_le h.norm_linear_le).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hpow hC]))

theorem mul (hx : GinibreAffineMatrixControl r C x x₀ x₁) (hy : GinibreAffineMatrixControl r D y y₀ y₁)
    (hr : 0≤r) (h1 : r≤1) :
    GinibreAffineMatrixControl r (C*‖y₀‖+‖x₀‖*D+4*C*D)
      (x*y) (x₀*y₀) (x₀*y₁+x₁*y₀) := by
  have hC := hx.constant_nonneg
  have hD := hy.constant_nonneg
  refine ⟨by positivity,?_,?_⟩
  · calc
      _ ≤ ‖x₀‖*‖y₁‖+‖x₁‖*‖y₀‖ := (norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖x₀‖*(D*r)+(C*r)*‖y₀‖ := by gcongr <;> first | exact hx.norm_linear_le | exact hy.norm_linear_le
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC hD) hr]
  · rw [show x*y-x₀*y₀-(x₀*y₁+x₁*y₀)=
      (x-x₀-x₁)*y₀+x₀*(y-y₀-y₁)+(x-x₀)*(y-y₀) by noncomm_ring]
    calc
      _ ≤ ‖x-x₀-x₁‖*‖y₀‖+‖x₀‖*‖y-y₀-y₁‖+‖x-x₀‖*‖y-y₀‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ (C*r^2)*‖y₀‖+‖x₀‖*(D*r^2)+(2*C*r)*(2*D*r) := by
        gcongr
        · exact hx.norm_remainder_le
        · exact hy.norm_remainder_le
        · exact hx.norm_deviation_le hr h1
        · exact hy.norm_deviation_le hr h1
      _ = _ := by ring

theorem inv_one [Nonempty F] (h : GinibreAffineMatrixControl r C x (1:M) x₁)
    (hr : 0≤r) (h1 : r≤1) (hSmall : 2*C*r≤1/2) :
    GinibreAffineMatrixControl r (C+8*C^2) x⁻¹ 1 (-x₁) := by
  let E := x-1
  have hC := h.constant_nonneg
  have hE : ‖E‖≤2*C*r := h.norm_deviation_le hr h1
  have hInvOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
  have hInv := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) x (by simp)
    (show (1/2:ℝ)<1 by norm_num) (by simpa only [hInvOne,norm_one,one_mul] using hE.trans hSmall)
  have hNorm : ‖x⁻¹‖≤2 := by
    simpa only [hInvOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using hInv.2
  have hAlg : x⁻¹-1-(-x₁)=x⁻¹*E*E-(E-x₁) := by
    have hl : x*(1-E)=1-E*E := by unfold E; noncomm_ring
    have hf := congrArg (fun Z : M ↦ x⁻¹*Z) hl
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hInv.1,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc] at hf
    have hDelta : x⁻¹-(1-E)=x⁻¹*E*E := by rw [hf]; abel
    calc
      _ = (x⁻¹-(1-E))-(E-x₁) := by abel
      _ = _ := by rw [hDelta]
  refine ⟨by positivity,?_,?_⟩
  · rw [norm_neg]
    exact h.norm_linear_le.trans (by nlinarith only [mul_nonneg (sq_nonneg C) hr])
  · rw [hAlg]
    calc
      _ ≤ ‖x⁻¹‖*‖E‖*‖E‖+‖E-x₁‖ := (norm_sub_le _ _).trans
        (add_le_add ((norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)) le_rfl)
      _ ≤ 2*(2*C*r)*(2*C*r)+C*r^2 := by
        gcongr
        exact h.norm_remainder_le
      _ = _ := by ring

end GinibreAffineMatrixControl

end NHBandPoisson
