module

public import NHBandPoisson.CrossoverPhysicalSpatialPinnedSource

/-! The spatial Schur mean and the special residual have global
squared Hilbert--Schmidt bounds before Volterra inversion. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace NHBandPoisson

section OrthogonalRows

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] {k : ℕ}
local notation "M" => Matrix I I ℂ
local notation "V" => Matrix I (Fin k) ℂ
local notation "A" => Matrix (Fin k) (Fin k) ℂ

def ginibreSpatialMeanCost (E Λ : J → M) (Q : V) (a : J → A) : ℝ :=
  ∑ i, ((a i)ᴴ * (Qᴴ * E i * Q) * a i * (flagConstraintCovariance (Λ i) Q)⁻¹).trace.re

set_option maxHeartbeats 2200000 in
theorem trace_re_ginibreSpatialFlagMean_adjoint_mul
    (E Λ : J → M) (Q : V) (a : J → A) (t : ℝ)
    (he : ∀ i, (E i).IsHermitian) (he' : ∀ i, E i * E i = E i)
    (hOrth : ∀ i j, i ≠ j → E i * E j = 0)
    (hΛ : ∀ i, (Λ i).IsHermitian) (hΛ' : ∀ i, Λ i * Λ i = (t : ℂ) • Λ i)
    (hC : ∀ i, (flagConstraintCovariance (Λ i) Q).PosDef) :
    let M₀ := ginibreSpatialProjectedFlagMean E Λ Q (1 : M) 1 a 0
    (M₀ᴴ * M₀).trace.re = t * ginibreSpatialMeanCost E Λ Q a := by
  classical
  let H (i : J) := E i * (Q * a i) * ((flagConstraintCovariance (Λ i) Q)⁻¹ * Qᴴ * Λ i)
  intro M₀
  have hMean : M₀ = ∑ i, H i := by
    simp only [M₀, ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, sub_zero, H]
  have hLocal (i : J) : ((H i)ᴴ * H i).trace.re = t *
      ((a i)ᴴ * (Qᴴ * E i * Q) * a i * (flagConstraintCovariance (Λ i) Q)⁻¹).trace.re := by
    simpa only [ginibreAmbientFlagMean, ginibreFlagMeanCost, Fintype.sum_unique, H] using
      (trace_re_ginibreAmbientFlagMean_adjoint_mul
        (fun _ : Unit ↦ E i) (fun _ : Unit ↦ Λ i) Q (a i) t (fun _ ↦ he i) (fun _ ↦ he' i)
        (fun p q h ↦ (h (Subsingleton.elim p q)).elim) (fun _ ↦ hΛ i) (fun _ ↦ hΛ' i) (fun _ ↦ hC i))
  have hOrth' (i j : J) (h : i ≠ j) : (H i)ᴴ * H j = 0 := by
    simp only [H, Matrix.conjTranspose_mul, (he i).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E i) (E j), hOrth i j h, Matrix.zero_mul]
    simp only [Matrix.mul_zero]
  rw [hMean, Matrix.conjTranspose_sum, Matrix.sum_mul]
  have hDiag (i : J) : (H i)ᴴ * (∑ j, H j) = (H i)ᴴ * H i := by
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · intro j _ hj
      exact hOrth' i j (Ne.symm hj)
    · simp
  simp only [hDiag, Matrix.trace_sum, Complex.re_sum, hLocal, ginibreSpatialMeanCost, Finset.mul_sum]

end OrthogonalRows

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "I" => J × F
local notation "N" => J × (F × F)
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ

theorem card_ginibreRingSpatialResidualBySite_row_support_le (hL : 3 ≤ l + 1)
    (Q : V) (B D : M) (a : J → ℂ) (ε : ℝ) (i : N) :
    ((Finset.univ : Finset N).filter (fun j ↦ ginibreRingSpatialResidualBySite Q B D a ε i j ≠ 0)).card ≤
      3 * (k + 1) * (k + 1) :=
  card_ginibreRingResidualBySite_row_support_le hL Q ((ε : ℂ) • (B - a i.1 • 1)) (D - a i.1 • 1) ε i

theorem trace_re_ginibreRingSpatialFlagMean_adjoint_mul (Q : V) (a : J → M)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let E := ginibreRingAmplitudeBlock (k := k + 1)
    let Λ := ginibreRingAmplitudeActive (k := k + 1)
    let M₀ := ginibreSpatialProjectedFlagMean E Λ Q (1 : Matrix I I ℂ) 1 a 0
    (M₀ᴴ * M₀).trace.re = (1 / 3) * ginibreSpatialMeanCost E Λ Q a := by
  intro E Λ M₀
  have he (i : J) : (E i).IsHermitian := by
    apply Matrix.PosSemidef.isHermitian
    rw [show E i = ginibreRingAmplitudeBlock i from rfl, ginibreRingAmplitudeBlock,
      Matrix.posSemidef_diagonal_iff]
    intro p
    split_ifs <;> simp
  have hΛ (i : J) : (Λ i).IsHermitian := by
    apply Matrix.PosSemidef.isHermitian
    rw [show Λ i = ginibreRingAmplitudeActive i from rfl, ginibreRingAmplitudeActive,
      Matrix.posSemidef_diagonal_iff]
    intro p
    unfold ginibreRingOrdinaryWeight
    split_ifs
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    · exact le_rfl
  have heMul (i j : J) : E i * E j = if i = j then E i else 0 := by
    change ginibreRingAmplitudeBlock i * ginibreRingAmplitudeBlock j = _
    rw [ginibreRingAmplitudeBlock, ginibreRingAmplitudeBlock, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst j
      ext p q
      by_cases hp : p.1 = i <;> simp [E, ginibreRingAmplitudeBlock, Matrix.diagonal_apply, hp]
    · ext p q
      by_cases hp : p.1 = i <;> simp [Matrix.diagonal_apply, hij, hp]
  have hΛMul (i : J) : Λ i * Λ i = (1 / 3 : ℂ) • Λ i := by
    change ginibreRingAmplitudeActive i * ginibreRingAmplitudeActive i = _
    unfold Λ ginibreRingAmplitudeActive
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext p
    by_cases hp : Adjacent i p.1 <;> simp [ginibreRingOrdinaryWeight, hp]
  apply trace_re_ginibreSpatialFlagMean_adjoint_mul E Λ Q a (1 / 3) he
    (fun i ↦ by simp only [heMul, ite_true]) (fun i j h ↦ by simp only [heMul, ite_eq_right h]) hΛ
  · intro i
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hΛMul i
  · exact hC

private theorem trace_re_spatialSiteDiagonal_energy (D : J → M) (ε : ℝ) :
    let X : Matrix N N ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then
      ((1 : M) ⊗ₖ ((ε : ℂ) • D i.1)) i.2 j.2 else 0
    (Xᴴ * X).trace.re = (k + 1 : ℝ) * ε ^ 2 * ∑ i, ginibreHilbertSchmidtSq (D i) := by
  intro X
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  have hRow (p : N) : directionLengthSq (X p) =
      ∑ q : F × F, ‖((1 : M) ⊗ₖ ((ε : ℂ) • D p.1)) p.2 q‖ ^ 2 := by
    rw [directionLengthSq, Fintype.sum_prod_type]
    change (∑ j : J, ∑ q : F × F, ‖if p.1 = j then
      ((1 : M) ⊗ₖ ((ε : ℂ) • D p.1)) p.2 q else 0‖ ^ 2) = _
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  simp_rw [hRow]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let Z := (ε : ℂ) • D i
  change (∑ p : F × F, ∑ q : F × F, ‖((1 : M) ⊗ₖ Z) p q‖ ^ 2) = _
  have hTrace : (∑ p : F × F, ∑ q : F × F, ‖((1 : M) ⊗ₖ Z) p q‖ ^ 2) =
      ((((1 : M) ⊗ₖ Z)ᴴ) * ((1 : M) ⊗ₖ Z)).trace.re := by
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
    rfl
  rw [hTrace, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.trace_kronecker, Complex.mul_re]
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
    add_zero, zero_mul, sub_zero]
  change (↑k + 1 : ℝ) * ginibreHilbertSchmidtSq ((ε : ℂ) • D i) = _
  rw [ginibreHilbertSchmidtSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

set_option maxHeartbeats 2200000 in
theorem trace_re_ginibreRingSpatialResidual_energy_le (Q : V) (B D : M) (a : J → ℂ) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let R := ginibreRingSpatialResidualBySite Q B D a ε
    let T (i : J) := (ε : ℂ) • (B - a i • (1 : M))
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
    (Rᴴ * R).trace.re ≤ 2 * ((k + 1 : ℝ) * ε ^ 2 *
      (∑ i, ginibreHilbertSchmidtSq (D - a i • (1 : M))) + ((k + 1 : ℝ) / 3) * X) := by
  intro R T X
  let G := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
    (1 : Matrix I I ℂ) 1 T 0
  let D₀ (i : J) := D - a i • (1 : M)
  let D₁ : Matrix N N ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then
    ((1 : M) ⊗ₖ ((ε : ℂ) • D₀ i.1)) i.2 j.2 else 0
  let e := (Equiv.prodAssoc J F F).symm
  let G₁ := (G ⊗ₖ (1 : M)).submatrix e e
  have hR : R = D₁ - G₁ := ginibreRingSpatialResidualBySite_eq_projectedMean Q B D a ε
  have hD := trace_re_spatialSiteDiagonal_energy D₀ ε
  change (D₁ᴴ * D₁).trace.re = _ at hD
  have hG : (Gᴴ * G).trace.re = (1 / 3) * X :=
    trace_re_ginibreRingSpatialFlagMean_adjoint_mul Q T hC
  have hG₁ : (G₁ᴴ * G₁).trace.re = (k + 1 : ℝ) * ((1 / 3) * X) := by
    unfold G₁
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, trace_ginibre_submatrix_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.trace_kronecker, Complex.mul_re]
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      add_zero, mul_zero, sub_zero, hG]
    ring
  have hSub : ((D₁ - G₁)ᴴ * (D₁ - G₁)).trace.re ≤
      2 * ((D₁ᴴ * D₁).trace.re + (G₁ᴴ * G₁).trace.re) := by
    simp only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq, directionLengthSq,
      Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (D₁ i j) (G₁ i j)) 2
    exact h.trans (by nlinarith only [sq_nonneg (‖D₁ i j‖ - ‖G₁ i j‖)])
  rw [hR]
  refine hSub.trans_eq ?_
  rw [hD, hG₁]
  ring

theorem sum_ginibreRingSpatialResidual_sq_rowNorms_le (Q : V) (B D : M) (a : J → ℂ) (ε : ℝ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let R := ginibreRingSpatialResidualBySite Q B D a ε
    let T (i : J) := (ε : ℂ) • (B - a i • (1 : M))
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T
    (∑ i : N, (Real.sqrt (∑ j : N, ‖R i j‖ ^ 2)) ^ 2) ≤ 2 * ((k + 1 : ℝ) * ε ^ 2 *
      (∑ i, ginibreHilbertSchmidtSq (D - a i • (1 : M))) + ((k + 1 : ℝ) / 3) * X) := by
  intro R T X
  have hRow (i : N) : (Real.sqrt (∑ j : N, ‖R i j‖ ^ 2)) ^ 2 = ∑ j : N, ‖R i j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [hRow]
  have h := trace_re_ginibreRingSpatialResidual_energy_le Q B D a ε hC
  simpa only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq, directionLengthSq] using h

theorem ginibreRingSpatialResidual_scale_le (Q : V) (B D : M) (a : J → ℂ) (ε W : ℝ)
    (hW : 0 < W) (hScale : W * (l + 1 : ℝ) * ε ^ 2 = 1)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {U T₀ : ℝ} (hU : 0 ≤ U) (hRatio : (l + 1 : ℝ) / W ≤ T₀)
    (hD : ∀ i, ginibreHilbertSchmidtSq (D - a i • (1 : M)) ≤ U) :
    let G := ginibreRingSpatialResidualBySite Q B D a ε
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      (fun i ↦ (ε : ℂ) • (B - a i • (1 : M)))
    (l + 1 : ℝ) * ginibreComplexFrobeniusSq G ≤ 2 * (k + 1 : ℝ) * T₀ * (U + W * X / 3) := by
  intro G X
  let L : ℝ := l + 1
  have hL : 0 < L := by unfold L; positivity
  have hScale' : L * ε ^ 2 = 1 / W := by
    apply (eq_div_iff hW.ne').mpr
    calc
      _ = W * L * ε ^ 2 := by ring
      _ = _ := hScale
  have hSum : (∑ i : J, ginibreHilbertSchmidtSq (D - a i • (1 : M))) ≤ L * U := by
    calc
      _ ≤ ∑ _ : J, U := Finset.sum_le_sum fun i _ ↦ hD i
      _ = _ := by simp [L, nsmul_eq_mul]
  have hX : 0 ≤ X := by
    let Y := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
      (1 : Matrix I I ℂ) 1 (fun i ↦ (ε : ℂ) • (B - a i • (1 : M))) 0
    have hY : (Yᴴ * Y).trace.re = (1 / 3) * X := trace_re_ginibreRingSpatialFlagMean_adjoint_mul Q _ hC
    have hP := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
    linarith only [hY, hP]
  change L * ginibreComplexFrobeniusSq G ≤ _
  rw [ginibreComplexFrobeniusSq_eq_trace_re]
  have h := trace_re_ginibreRingSpatialResidual_energy_le Q B D a ε hC
  change (Gᴴ * G).trace.re ≤ 2 * ((k + 1 : ℝ) * ε ^ 2 *
    (∑ i, ginibreHilbertSchmidtSq (D - a i • (1 : M))) + ((k + 1 : ℝ) / 3) * X) at h
  calc
    _ ≤ L * (2 * ((k + 1 : ℝ) * ε ^ 2 * (L * U) + ((k + 1 : ℝ) / 3) * X)) := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) hL.le
      gcongr
    _ = 2 * (k + 1 : ℝ) * (L / W) * (U + W * X / 3) := by
      calc
        _ = 2 * (k + 1 : ℝ) * L * ((L * ε ^ 2) * U + X / 3) := by ring
        _ = _ := by rw [hScale']; field_simp
    _ ≤ _ := by gcongr

theorem trace_re_ginibreRingAmplitudeMass_mul_inv_le (Q : V) (i : J)
    (hC : (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
    let F₀ := Qᴴ * ginibreRingAmplitudeBlock i * Q
    (F₀ * C⁻¹).trace.re ≤ 3 * (k + 1 : ℝ) := by
  intro C F₀
  let E := ginibreRingAmplitudeBlock (k := k + 1) i
  let Λ := ginibreRingAmplitudeActive (k := k + 1) i
  have hSite : ((3 : ℂ) • Λ - E).PosSemidef := by
    have hDiag : (3 : ℂ) • Λ - E = Matrix.diagonal (fun p : I ↦
        3 * ginibreRingOrdinaryWeight i p.1 - if p.1 = i then 1 else 0) := by
      ext p q
      by_cases h : p = q
      · subst q
        simp [Λ, E, ginibreRingAmplitudeActive, ginibreRingAmplitudeBlock]
      · simp [Λ, E, ginibreRingAmplitudeActive, ginibreRingAmplitudeBlock, Matrix.diagonal_apply_ne _ h]
    rw [hDiag, Matrix.posSemidef_diagonal_iff]
    intro p
    by_cases h : p.1 = i
    · have hAdj : Adjacent i i := Or.inl rfl
      simp [ginibreRingOrdinaryWeight, h, hAdj]
    · by_cases hAdj : Adjacent i p.1
      · simp [ginibreRingOrdinaryWeight, h, hAdj]
      · simp [ginibreRingOrdinaryWeight, h, hAdj]
  have hGap : ((3 : ℂ) • C - F₀).PosSemidef := by
    have hP := hSite.conjTranspose_mul_mul_same Q
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, E, Λ,
      C, F₀, flagConstraintCovariance] using hP
  have hTrace := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _ hGap
    hC.inv.posSemidef)).1
  have hUnit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  change 0 ≤ (((3 : ℂ) • C - F₀) * C⁻¹).trace.re at hTrace
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hUnit, Matrix.trace_sub] at hTrace
  have hReal : (((3 : ℂ) • (1 : M)).trace).re = 3 * (k + 1 : ℝ) := by
    rw [Matrix.trace_smul]
    simp [smul_eq_mul, Complex.mul_re, Matrix.trace_one, Complex.add_re]
  change 0 ≤ (((3 : ℂ) • (1 : M)).trace).re - (F₀ * C⁻¹).trace.re at hTrace
  rw [hReal] at hTrace
  exact sub_nonneg.mp hTrace

theorem ginibreSpatialMeanCost_scalar_le (Q : V) (a : J → ℂ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (fun i ↦ a i • (1 : M)) ≤
      3 * (k + 1 : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  unfold ginibreSpatialMeanCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
  let F₀ := Qᴴ * ginibreRingAmplitudeBlock i * Q
  have hShift : ((a i • (1 : M))ᴴ * F₀ * (a i • (1 : M)) * C⁻¹).trace.re =
      ‖a i‖ ^ 2 * (F₀ * C⁻¹).trace.re := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hConj : a i * star (a i) = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      change a i * (starRingEnd ℂ) (a i) = _
      exact Complex.mul_conj' (a i)
    rw [hConj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change ((a i • (1 : M))ᴴ * F₀ * (a i • (1 : M)) * C⁻¹).trace.re ≤ _
  rw [hShift, mul_comm (3 * (k + 1 : ℝ))]
  exact mul_le_mul_of_nonneg_left (trace_re_ginibreRingAmplitudeMass_mul_inv_le Q i (hC i)) (sq_nonneg _)

private theorem trace_re_add_energy_le {A : Type*} [Fintype A] (X Y : Matrix A A ℂ)
    {η : ℝ} (hη : 0 < η) :
    ((X + Y)ᴴ * (X + Y)).trace.re ≤
      (1 + η) * (Xᴴ * X).trace.re + (1 + η⁻¹) * (Yᴴ * Y).trace.re := by
  simp only [trace_re_conjTranspose_mul_eq_sum_directionLengthSq, directionLengthSq,
    Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  let x := ‖X i j‖
  let y := ‖Y i j‖
  have hNorm : ‖X i j + Y i j‖ ^ 2 ≤ (x + y) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  refine hNorm.trans ((mul_le_mul_iff_of_pos_left hη).mp ?_)
  have hInv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
  calc
    η * (x + y) ^ 2 ≤ η * (x + y) ^ 2 + (η * x - y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = η * ((1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2) := by
      calc
        _ = η * x ^ 2 + η ^ 2 * x ^ 2 + η * y ^ 2 + y ^ 2 := by ring
        _ = η * x ^ 2 + η ^ 2 * x ^ 2 + η * y ^ 2 + (η * η⁻¹) * y ^ 2 := by rw [hInv, one_mul]
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem ginibreSpatialMeanCost_le_shifted (Q : V) (A : J → M) (a : J → ℂ)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η : ℝ} (hη : 0 < η) :
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
    X A ≤ (1 + η) * X (fun i ↦ A i - a i • (1 : M)) +
      (1 + η⁻¹) * (3 * (k + 1 : ℝ) * ∑ i, ‖a i‖ ^ 2) := by
  intro X
  let E := ginibreRingAmplitudeBlock (l := l) (k := k + 1)
  let Λ := ginibreRingAmplitudeActive (l := l) (k := k + 1)
  let G (T : J → M) := ginibreSpatialProjectedFlagMean E Λ Q (1 : Matrix I I ℂ) 1 T 0
  let S (i : J) := a i • (1 : M)
  have hAdd (T₁ T₂ : J → M) : G (T₁ + T₂) = G T₁ + G T₂ := by
    simp only [G, ginibreSpatialProjectedFlagMean, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      sub_zero, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hSplit : G A = G (A - S) + G S := by
    rw [← hAdd, sub_add_cancel]
  have hEnergy (T : J → M) : ((G T)ᴴ * G T).trace.re = (1 / 3) * X T :=
    trace_re_ginibreRingSpatialFlagMean_adjoint_mul Q T hC
  have hCompare := trace_re_add_energy_le (G (A - S)) (G S) hη
  rw [← hSplit, hEnergy, hEnergy, hEnergy] at hCompare
  have hX : X A ≤ (1 + η) * X (A - S) + (1 + η⁻¹) * X S := by
    linarith only [hCompare]
  refine hX.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (ginibreSpatialMeanCost_scalar_le Q a hC)
    (by positivity : 0 ≤ 1 + η⁻¹)

theorem ginibreRingSpatialPinEnergy_unshifted_le (Q : V) (A : M) (a : J → ℂ) (ε W : ℝ)
    (hW : 0 ≤ W) (hScale : W * (l + 1 : ℝ) * ε ^ 2 = 1)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    {η K : ℝ} (hη : 0 < η) (ha : ∀ i, ‖a i‖ ≤ K) :
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q
    W * X (fun _ ↦ (ε : ℂ) • A) ≤ (1 + η) * (W * X (fun i ↦ (ε : ℂ) • (A - a i • (1 : M)))) +
      (1 + η⁻¹) * (3 * (k + 1 : ℝ) * K ^ 2) := by
  intro X
  let δ (i : J) := (ε : ℂ) * a i
  have hTarget (i : J) : (ε : ℂ) • A - δ i • (1 : M) = (ε : ℂ) • (A - a i • (1 : M)) := by
    rw [smul_sub, smul_smul]
  have h := ginibreSpatialMeanCost_le_shifted Q (fun _ ↦ (ε : ℂ) • A) δ hC hη
  change X (fun _ ↦ (ε : ℂ) • A) ≤ (1 + η) * X (fun i ↦ (ε : ℂ) • A - δ i • (1 : M)) +
    (1 + η⁻¹) * (3 * (k + 1 : ℝ) * ∑ i, ‖δ i‖ ^ 2) at h
  simp_rw [hTarget] at h
  have hSq : (∑ i : J, ‖δ i‖ ^ 2) ≤ (l + 1 : ℝ) * ε ^ 2 * K ^ 2 := by
    calc
      _ ≤ ∑ _ : J, ε ^ 2 * K ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [δ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; ring
  have hBound := mul_le_mul_of_nonneg_left h hW
  rw [mul_add] at hBound
  refine hBound.trans ?_
  rw [mul_left_comm W (1 + η)]
  apply add_le_add le_rfl
  calc
    _ ≤ W * ((1 + η⁻¹) * (3 * (k + 1 : ℝ) * ((l + 1 : ℝ) * ε ^ 2 * K ^ 2))) := by
      gcongr
    _ = (W * (l + 1 : ℝ) * ε ^ 2) * ((1 + η⁻¹) * (3 * (k + 1 : ℝ) * K ^ 2)) := by ring
    _ = _ := by rw [hScale, one_mul]

end NHBandPoisson
