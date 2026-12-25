module

public import NHBandPoisson.GinibreComplexRadialWeight
public import NHBandPoisson.GinibreWishartNormalizationBound

/-! Uniform exponential decay on the faces of a small box about the radial saddle. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "X" => F × F → ℂ

theorem norm_ginibreComplexHermitianMatrix_le (x : X) :
    ‖ginibreComplexHermitianMatrix x‖ ≤ 2*‖x‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreComplexHermitianMatrix_above _ h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [norm_le_pi_norm x (i,j),norm_le_pi_norm x (j,i)]
  · rw [ginibreComplexHermitianMatrix_diag]
    linarith only [norm_nonneg x,norm_le_pi_norm x (i,i)]
  · rw [ginibreComplexHermitianMatrix_below _ h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [norm_le_pi_norm x (i,j),norm_le_pi_norm x (j,i)]

private theorem one_half_pow_le_det_re_of_near_one (A : M) (hA : A.PosDef)
    (hNear : (k:ℝ)*‖A-(1:M)‖ ≤ 1/2) :
    (1/2:ℝ)^k ≤ A.det.re := by
  let r := hA.isHermitian.eigenvalues
  have hR (i : F) : (1/2:ℝ) ≤ r i := by
    have h := (abs_eigenvalue_sub_one_le_entrywise A hA.isHermitian i).trans hNear
    change |r i-1| ≤ 1/2 at h
    linarith only [(abs_le.mp h).1]
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change _ ≤ (∏ i, (r i:ℂ)).re
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hHalf (i : F) (_ : i ∈ Finset.univ) : (0:ℝ)≤1/2 := by norm_num
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ hHalf (fun i _ ↦ hR i))

/-- A displaced real face stays away from the maximum of the Wishart density.
The insertion is evaluated at the actual complex matrix. -/
theorem norm_ginibreComplexRadialWeight_face_le (n : ℕ) (P : M → ℂ)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t < 1)
    (hNear : (k:ℝ)*(2*a+(k:ℝ)^3*b) ≤ 1/2)
    (hFar : (k:ℝ)^2*t+(k:ℝ)^3*b < a)
    (x : F × F → ℝ) (hx : ∀ j, |x j| ≤ a) (hFace : ∃ j, |x j| = a)
    (E : M) (hE : ‖E‖ ≤ b) :
    let S := (1:M)+ginibreHermitianRealCoordinates x
    let w : ℝ := ((k+n:ℕ):ℝ)
    ‖ginibreComplexRadialWeight w n P (S+E)‖ ≤
      ((1/2:ℝ)^k)⁻¹^k *
        Real.exp (w*((k:ℝ)*(b+(k:ℝ)^3*b)-(k:ℝ)-ginibreWishartScalarGap t)) * ‖P (S+E)‖ := by
  let S := (1:M)+ginibreHermitianRealCoordinates x
  let η := (k:ℝ)^3*b
  let T := S+η • (1:M)
  let w : ℝ := ((k+n:ℕ):ℝ)
  let D := (1/2:ℝ)^k
  have hw : 0 ≤ w := by positivity
  have hη : 0 ≤ η := by positivity
  have hD : 0 < D := by positivity
  have hHermS : S.IsHermitian :=
    Matrix.isHermitian_one.add (isHermitian_ginibreHermitianRealCoordinates x)
  have hHermE : (η • (1:M)).IsHermitian := by
    apply Matrix.IsHermitian.smul Matrix.isHermitian_one
    exact IsSelfAdjoint.all η
  have hHermT : T.IsHermitian := hHermS.add hHermE
  have hxNorm : ‖(fun j : F × F ↦ (x j:ℂ))‖ ≤ a :=
    (pi_norm_le_iff_of_nonneg ha.le).mpr fun j ↦ by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hx j
  have hSN : ‖S-(1:M)‖ ≤ 2*a := by
    rw [show S-(1:M)=ginibreHermitianRealCoordinates x by unfold S; abel,
      ← ginibreComplexHermitianMatrix_real]
    exact (norm_ginibreComplexHermitianMatrix_le _).trans (by gcongr)
  have hSLower : a ≤ ‖S-(1:M)‖ := by
    rw [show S-(1:M)=ginibreHermitianRealCoordinates x by unfold S; abel,
      ← ginibreComplexHermitianMatrix_real]
    obtain ⟨j,hj⟩ := hFace
    have h := (norm_le_pi_norm (fun j : F × F ↦ (x j:ℂ)) j).trans
      (by simpa only [ginibreComplexHermitianReadout_matrix] using
        norm_ginibreComplexHermitianReadout_le (ginibreComplexHermitianMatrix (fun j ↦ (x j:ℂ))))
    simpa only [Complex.norm_real,Real.norm_eq_abs,hj] using h
  have hOne : ‖(1:M)‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  have hShift : ‖η • (1:M)‖ ≤ η := by
    rw [norm_smul,Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη hOne
  have hTN : ‖T-(1:M)‖ ≤ 2*a+η := by
    rw [show T-(1:M) = (S-(1:M))+η • (1:M) by unfold T; abel]
    exact (norm_add_le _ _).trans (add_le_add hSN hShift)
  have hTN' : (k:ℝ)*‖T-(1:M)‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hTN (by positivity)).trans hNear
  have hSPos : S.PosDef := posDef_of_entrywise_near_one S hHermS (by
    have hN := (mul_le_mul_of_nonneg_left hSN (by positivity : 0 ≤ (k:ℝ))).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) (by positivity : 0 ≤ (k:ℝ))).trans hNear)
    linarith)
  have hTPos : T.PosDef := posDef_of_entrywise_near_one T hHermT (by linarith)
  have hTFar : (k:ℝ)^2*t < ‖T-(1:M)‖ := by
    have hEq : S-(1:M) = (T-(1:M))-η • (1:M) := by unfold T; abel
    rw [hEq] at hSLower
    have hh := hSLower.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hShift))
    linarith
  have hGap := ginibreWishartScalarGap_le_trace_sub_log T hTPos ht ht' hTFar
  have hDet := one_half_pow_le_det_re_of_near_one T hTPos hTN'
  have hRad : Real.exp (-w*T.trace.re)*T.det.re^n ≤
      D⁻¹^k * Real.exp (-w*((k:ℝ)+ginibreWishartScalarGap t)) := by
    have hK : 0 < D^k := pow_pos hD _
    rw [inv_pow,mul_comm (D^k)⁻¹,← div_eq_mul_inv]
    apply (le_div_iff₀ hK).mpr
    calc
      _ ≤ (Real.exp (-w*T.trace.re)*T.det.re^n)*T.det.re^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDet k)
          (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (hD.le.trans hDet) _))
      _ = Real.exp (-w*(T.trace.re-Real.log T.det.re)) :=
        ginibreWishartWeight_mul_det_pow n T hTPos
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hw)
        linarith
  dsimp only
  calc
    _ ≤ Real.exp (w*(k:ℝ)*(b+η))*(Real.exp (-w*T.trace.re)*T.det.re^n)*‖P (S+E)‖ :=
      norm_ginibreComplexRadialWeight_add_le w hw n P S E hSPos.posSemidef hb hE
    _ ≤ Real.exp (w*(k:ℝ)*(b+η))*(D⁻¹^k *
          Real.exp (-w*((k:ℝ)+ginibreWishartScalarGap t)))*‖P (S+E)‖ := by gcongr
    _ = _ := by
      rw [mul_left_comm,← Real.exp_add]
      congr 3
      unfold w η
      ring

end NHBandPoisson
