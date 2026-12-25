module

public import NHBandPoisson.GinibreSchurFrameQuadratic

/-! In the local frame gauge, ellipticity controls the matrix appearing
in the scalar-source correction. The two differences give two powers
of the local increment. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix I I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem trace_ginibreSchurFrame_gauge_quadratic (H T C : M) (h : IsUnit H.det) :
    let U := Hᴴ*T*H⁻¹ᴴ
    (Uᴴ*U*(Hᴴ*C*H)).trace=(Tᴴ*(H*Hᴴ)*T*C).trace := by
  intro U
  have hR : H⁻¹ᴴ*Hᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ h,Matrix.conjTranspose_one]
  have hEq : Uᴴ*U*(Hᴴ*C*H) = H⁻¹*(Tᴴ*H*Hᴴ*T*(H⁻¹ᴴ*Hᴴ)*C)*H := by
    simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hEq,hR,Matrix.mul_one,Matrix.trace_mul_comm _ H,← Matrix.mul_assoc H H⁻¹,
    Matrix.mul_nonsing_inv _ h,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_ginibreSchurFrame_gauge_cross (H T F C : M) (h : IsUnit H.det) :
    let U := Hᴴ*T*H⁻¹ᴴ
    let P := H⁻¹*F*H⁻¹ᴴ
    let Q := Hᴴ*C*H
    (Uᴴ*P*Q).trace=(Tᴴ*F*C).trace := by
  intro U P Q
  have hR : H⁻¹ᴴ*Hᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ h,Matrix.conjTranspose_one]
  have hEq : Uᴴ*P*Q = H⁻¹*(Tᴴ*(H*H⁻¹)*F*(H⁻¹ᴴ*Hᴴ)*C)*H := by
    simp only [U,P,Q,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hEq,hR,Matrix.mul_nonsing_inv _ h,Matrix.mul_one,Matrix.mul_one,Matrix.trace_mul_comm _ H,
    ← Matrix.mul_assoc H H⁻¹,Matrix.mul_nonsing_inv _ h,Matrix.one_mul]

theorem norm_ginibreSchurFramePairing_scalar_error_le_of_gauge
    (F S H : J → M) (T : M) (e : Equiv.Perm J)
    (hH : ∀ i, IsUnit (H i).det) (hS : ∀ i, IsUnit (S i).det)
    (hF : ∀ i, F i=H i*(H i)ᴴ)
    (hMean : ∀ i, S i=(1/3:ℂ) • (F i+F (e i)+F (e.symm i)))
    (ν : J → ℝ) (hν : ∀ i, 0 ≤ ν i) {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hEll : ∀ i, ((H i)ᴴ*(S i)⁻¹*H i-(a:ℂ) • (1:M)).PosSemidef)
    (hP : ∀ i, ‖(H i)⁻¹*(F i-F (e i))*(H i)⁻¹ᴴ‖ ≤ C*ν i)
    (hQ : ∀ i, HS ((H i)ᴴ*((S i)⁻¹-(S (e i))⁻¹)*H i) ≤ (C*ν i)^2) :
    ‖ginibreSchurFramePairing F S T 1-(Fintype.card J:ℂ)*star T.trace‖ ≤
      C^2/3 * Real.sqrt (ginibreSchurFrameCost F S T/a) * Real.sqrt (∑ i, (ν i)^4) := by
  let U (i : J) := (H i)ᴴ*T*(H i)⁻¹ᴴ
  let P (i : J) := (H i)⁻¹*(F i-F (e i))*(H i)⁻¹ᴴ
  let Q (i : J) := (H i)ᴴ*((S i)⁻¹-(S (e i))⁻¹)*H i
  let G (i : J) := (H i)ᴴ*(S i)⁻¹*H i
  let μ (i : J) := Real.sqrt (HS (U i))
  have hμ (i : J) : 0 ≤ μ i := Real.sqrt_nonneg _
  have hμSq (i : J) : (μ i)^2 = HS (U i) := Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)
  have hEnergy (i : J) : a*HS (U i) ≤ ((U i)ᴴ*U i*G i).trace.re := by
    have h := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _
      _ (Matrix.posSemidef_conjTranspose_mul_self (U i)) (hEll i))).1
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
      smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,sub_nonneg,ginibreComplexFrobeniusSq_eq_trace_re] using h
  have hSums : (∑ i, HS (U i)) ≤ ginibreSchurFrameCost F S T/a := by
    apply (le_div_iff₀ ha).2
    rw [mul_comm,Finset.mul_sum,ginibreSchurFrameCost,ginibreSchurFramePairing,Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ (hEnergy i).trans_eq ?_
    rw [trace_ginibreSchurFrame_gauge_quadratic (H i) T (S i)⁻¹ (hH i),hF]
  have hPoint (i : J) : ‖((U i)ᴴ*P i*Q i).trace‖ ≤ C^2*(μ i*(ν i)^2) := by
    have hPSq : ‖P i‖^2 ≤ (C*ν i)^2 := pow_le_pow_left₀ (norm_nonneg _) (hP i) _
    have hPQ : HS (P i*Q i) ≤ (C*ν i)^2*(C*ν i)^2 :=
      (ginibreComplexFrobeniusSq_mul_le _ _).trans
        (mul_le_mul hPSq (hQ i) (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _))
    apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (mul_nonneg (hμ i) (sq_nonneg _)))
    have h := sq_norm_trace_mul_le_ginibreComplexFrobeniusSq (U i)ᴴ (P i*Q i)
    rw [← Matrix.mul_assoc,ginibreComplexFrobeniusSq_adj] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hPQ (ginibreComplexFrobeniusSq_nonneg _)).trans_eq ?_)
    simp only [mul_pow,hμSq]
    ring
  have hCross : (∑ i, μ i*(ν i)^2) ≤
      Real.sqrt (ginibreSchurFrameCost F S T/a)*Real.sqrt (∑ i, (ν i)^4) := by
    have hν' : 0 ≤ ∑ i, (ν i)^4 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hν i) _
    have hA : 0 ≤ ginibreSchurFrameCost F S T/a :=
      (Finset.sum_nonneg fun i _ ↦ ginibreComplexFrobeniusSq_nonneg (U i)).trans hSums
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hν']
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) μ (fun i ↦ (ν i)^2)
    simp only [hμSq,← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hSums hν')
  rw [ginibreSchurFramePairing_scalar_error_eq F S T e hS hMean,norm_mul,
    show ‖(1/3:ℂ)‖=(1/3:ℝ) by norm_num]
  have hTotal : (∑ i, ‖(Tᴴ*(F i-F (e i))*((S i)⁻¹-(S (e i))⁻¹)).trace‖) ≤
      C^2*(Real.sqrt (ginibreSchurFrameCost F S T/a)*Real.sqrt (∑ i, (ν i)^4)) := by
    calc
      _ ≤ ∑ i, C^2*(μ i*(ν i)^2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← trace_ginibreSchurFrame_gauge_cross (H i) T (F i-F (e i))
          ((S i)⁻¹-(S (e i))⁻¹) (hH i)]
        exact hPoint i
      _ = C^2*∑ i, μ i*(ν i)^2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C^2*(Real.sqrt (ginibreSchurFrameCost F S T/a)*Real.sqrt (∑ i, (ν i)^4)) := by
        exact mul_le_mul_of_nonneg_left hCross (sq_nonneg _)

  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hTotal) (by norm_num)).trans_eq (by ring)

end NHBandPoisson
