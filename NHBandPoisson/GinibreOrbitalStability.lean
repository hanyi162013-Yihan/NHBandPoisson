module

public import NHBandPoisson.GinibreOrbitalInsertion
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The microscopic orbital source is Lipschitz in the unitary angle. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

omit [Nonempty I] in
private theorem ginibreComplexFrobeniusSq_mul_right_le (A B : M) :
    HS (A*B)≤‖B‖^2*HS A := by
  rw [← ginibreComplexFrobeniusSq_adj (A*B),Matrix.conjTranspose_mul]
  exact (ginibreComplexFrobeniusSq_mul_le Bᴴ Aᴴ).trans_eq (by
    rw [Matrix.l2_opNorm_conjTranspose,ginibreComplexFrobeniusSq_adj])

theorem norm_ginibreOrbitalExponent_angle_sub_le (D : M) (u v : ComplexUnitary I) :
    ‖ginibreOrbitalExponent D u-ginibreOrbitalExponent D v‖≤
      2*‖u.val-v.val‖*HS D := by
  let T := u.val-v.val
  let C := u.valᴴ*D*u.val-v.valᴴ*D*v.val
  have hC : C=Tᴴ*D*u.val+v.valᴴ*D*T := by
    unfold C T
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have hF : HS C≤4*‖T‖^2*HS D := by
    have hu : ‖u.val‖=1 := CStarRing.norm_coe_unitary u
    have hv : ‖v.valᴴ‖=1 := by rw [Matrix.l2_opNorm_conjTranspose,CStarRing.norm_coe_unitary v]
    have h₁ : HS (Tᴴ*D*u.val)≤‖T‖^2*HS D := by
      calc
        _ ≤ ‖u.val‖^2*HS (Tᴴ*D) := ginibreComplexFrobeniusSq_mul_right_le _ _
        _ = HS (Tᴴ*D) := by rw [hu,one_pow,one_mul]
        _ ≤ _ := (ginibreComplexFrobeniusSq_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    have h₂ : HS (v.valᴴ*D*T)≤‖T‖^2*HS D := by
      calc
        _ ≤ ‖T‖^2*HS (v.valᴴ*D) := ginibreComplexFrobeniusSq_mul_right_le _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((ginibreComplexFrobeniusSq_mul_le _ _).trans_eq (by rw [hv,one_pow,one_mul])) (sq_nonneg _)
    rw [hC]
    exact (ginibreComplexFrobeniusSq_add_le _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq (by ring))
  have hTr : ginibreOrbitalExponent D u-ginibreOrbitalExponent D v=(C*Dᴴ).trace := by
    unfold C
    rw [ginibreOrbitalExponent_eq_trace_sub,ginibreOrbitalExponent_eq_trace_sub,
      Matrix.sub_mul,Matrix.trace_sub]
    abel
  rw [hTr]
  apply (sq_le_sq₀ (norm_nonneg _) (by
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg T)) (ginibreComplexFrobeniusSq_nonneg _))).mp
  refine (sq_norm_trace_mul_le_ginibreComplexFrobeniusSq _ _).trans ?_
  rw [ginibreComplexFrobeniusSq_adj]
  exact (mul_le_mul_of_nonneg_right hF (ginibreComplexFrobeniusSq_nonneg _)).trans_eq (by ring)

theorem norm_complexExp_sub_le_of_re_nonpos {z w : ℂ} (hz : z.re≤0) (hw : w.re≤0) :
    ‖Complex.exp z-Complex.exp w‖≤‖z-w‖ := by
  let f (t : ℝ) := Complex.exp (w+(t:ℂ)*(z-w))
  let f' (t : ℝ) := f t*(z-w)
  have hDeriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have h := ((hasDerivAt_id (t:ℂ)).comp_ofReal.mul_const (z-w)).const_add w
    simpa only [f,f',id_eq,one_mul] using h.cexp
  have hBound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖f' t‖≤‖z-w‖ := by
    have hRe : (w+(t:ℂ)*(z-w)).re≤0 := by
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        sub_zero,Complex.sub_re]
      have h₁ := mul_nonpos_of_nonneg_of_nonpos ht.1 hz
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hw
      nlinarith
    change ‖Complex.exp (w+(t:ℂ)*(z-w))*(z-w)‖≤_
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) ((Real.exp_le_exp.mpr hRe).trans_eq Real.exp_zero)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hDeriv t).hasDerivWithinAt) hBound
  simpa [f] using h

theorem norm_ginibreOrbitalInsertion_angle_sub_le (D : M) (u v : ComplexUnitary I) :
    ‖ginibreOrbitalInsertion D u-ginibreOrbitalInsertion D v‖≤
      2*‖u.val-v.val‖*HS D := by
  have hRe (w : ComplexUnitary I) : (ginibreOrbitalExponent D w).re≤0 := by
    rw [ginibreOrbitalExponent_re]
    linarith [ginibreComplexFrobeniusSq_nonneg (w.valᴴ*D*w.val-D)]
  exact (norm_complexExp_sub_le_of_re_nonpos (hRe u) (hRe v)).trans
    (norm_ginibreOrbitalExponent_angle_sub_le D u v)

end NHBandPoisson
