module

public import NHBandPoisson.SchurFlagRingOrdinaryFactors
public import NHBandPoisson.SchurFlagRingFrameAction
public import NHBandPoisson.GinibreSpecialFlavorEnvelope
public import NHBandPoisson.GinibreRegressionMeanEnergy

/-! The special determinant bound for the amplitude coordinates of the actual ring. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "P" => Fin (k*l)
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix I F ℂ
local notation "M" => Matrix F F ℂ

private theorem ginibreRingAmplitudeBlock_posSemidef (i : J) :
    (ginibreRingAmplitudeBlock (k:=k) i).PosSemidef := by
  rw [ginibreRingAmplitudeBlock,Matrix.posSemidef_diagonal_iff]
  intro p
  split_ifs <;> simp

private theorem ginibreRingAmplitudeActive_posSemidef (i : J) :
    (ginibreRingAmplitudeActive (k:=k) i).PosSemidef := by
  rw [ginibreRingAmplitudeActive,Matrix.posSemidef_diagonal_iff]
  intro p
  unfold ginibreRingOrdinaryWeight
  split_ifs
  · exact Complex.nonneg_iff.mpr ⟨by norm_num,by norm_num⟩
  · exact le_rfl

private theorem ginibreRingAmplitudeBlock_mul (i j : J) :
    ginibreRingAmplitudeBlock (k:=k) i * ginibreRingAmplitudeBlock j =
      if i=j then ginibreRingAmplitudeBlock i else 0 := by
  rw [ginibreRingAmplitudeBlock,ginibreRingAmplitudeBlock,Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hij : i=j
  · subst j
    by_cases hp : p.1=i <;> simp [Matrix.diagonal_apply,hp]
  · by_cases hp : p.1=i
    · simp [Matrix.diagonal_apply,hij,hp]
    · simp [Matrix.diagonal_apply,hij,hp]

private theorem ginibreRingAmplitudeActive_mul_self (i : J) :
    ginibreRingAmplitudeActive (k:=k) i * ginibreRingAmplitudeActive i =
      (1/3:ℂ) • ginibreRingAmplitudeActive i := by
  unfold ginibreRingAmplitudeActive
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
  congr 1
  funext p
  by_cases hp : Adjacent i p.1 <;> simp [ginibreRingOrdinaryWeight,hp]

private theorem sum_ginibreRingAmplitudeBlock :
    (∑ i : J, ginibreRingAmplitudeBlock (k:=k) i) = 1 := by
  ext p q
  by_cases hp : p=q
  · subst q
    simp [ginibreRingAmplitudeBlock,Matrix.sum_apply]
  · simp [ginibreRingAmplitudeBlock,Matrix.sum_apply,Matrix.diagonal_apply_ne _ hp,
      Matrix.one_apply_ne hp]

private theorem sum_ginibreRingAmplitudeActive (hL : 3 ≤ l+1) :
    (∑ i : J, ginibreRingAmplitudeActive (k:=k) i) = 1 := by
  ext p q
  by_cases hp : p=q
  · subst q
    simp only [Matrix.sum_apply,ginibreRingAmplitudeActive,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,
      ginibreRingOrdinaryWeight]
    have hs (i : J) : Adjacent i p.1 ↔ Adjacent p.1 i := ⟨adjacent_symm,adjacent_symm⟩
    simp only [hs]
    rw [sum_if_adjacent_eq_neighbors hL p.1 (fun _ ↦ (1/3:ℂ))]
    norm_num
  · simp [ginibreRingAmplitudeActive,Matrix.sum_apply,Matrix.diagonal_apply_ne _ hp,
      Matrix.one_apply_ne hp]

theorem ginibreRingAmplitudeActive_eq (i : J) :
    ginibreRingAmplitudeActive (k:=k) i =
      (1/3:ℂ) • ∑ j : J, if Adjacent i j then ginibreRingAmplitudeBlock j else 0 := by
  ext p q
  by_cases hp : p=q
  · subst q
    simp only [ginibreRingAmplitudeActive,Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.sum_apply,
      Matrix.ite_apply,ginibreRingAmplitudeBlock,Matrix.zero_apply,smul_eq_mul,ginibreRingOrdinaryWeight]
    rw [Finset.sum_eq_single p.1]
    · by_cases h : Adjacent i p.1 <;> simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · simp [ginibreRingAmplitudeActive,ginibreRingAmplitudeBlock,Matrix.smul_apply,Matrix.sum_apply,
      Matrix.ite_apply,Matrix.diagonal_apply_ne _ hp]

theorem ginibreRingAmplitudeBlock_gram (Q : V) (i : J) :
    Qᴴ*ginibreRingAmplitudeBlock i*Q =
      (Q.submatrix (Prod.mk i) id)ᴴ*(Q.submatrix (Prod.mk i) id) := by
  ext a b
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [ginibreRingAmplitudeBlock,Matrix.mul_diagonal,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem ginibreRingAmplitudeActive_gram (Q : V) (i : J) :
    flagConstraintCovariance (ginibreRingAmplitudeActive i) Q =
      (1/3:ℂ) • ∑ j : J, if Adjacent i j then
        (Q.submatrix (Prod.mk j) id)ᴴ*(Q.submatrix (Prod.mk j) id) else 0 := by
  rw [flagConstraintCovariance,ginibreRingAmplitudeActive_eq,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Adjacent i j <;> simp [h,ginibreRingAmplitudeBlock_gram]

private theorem ginibreRingAmplitude_mass_eq (d : R ≃ Site (k+n) (l+1))
    (u : ComplexUnitary R) (Q : V) (B : J → M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b) (i : J) :
    (Q.submatrix (Prod.mk i) id)ᴴ*(Q.submatrix (Prod.mk i) id) =
      schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i := by
  have hQ : Q.submatrix (Prod.mk i) id = B i := by
    ext a b
    exact (hB i).2.2 a b
  rw [hQ,(hB i).1.isHermitian.eq,(hB i).2.1]

theorem ginibreRingAmplitudeActive_gram_eq_blockCovariance
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (B : J → M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b) (i : J) :
    flagConstraintCovariance (ginibreRingAmplitudeActive i) Q =
      schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i := by
  rw [ginibreRingAmplitudeActive_gram,schurFlagRingBlockCovariance,
    schurFlagRingRawBlockCovariance_eq_adjacent_sum]
  simp only [ginibreRingAmplitude_mass_eq d u Q B hB]

theorem ginibreRingAmplitudeActive_gram_posDef (hL : 3 ≤ l+1)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (B : J → M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b) (i : J) :
    (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef := by
  rw [ginibreRingAmplitudeActive_gram_eq_blockCovariance d u Q B hB,
    schurFlagRingBlockCovariance_eq_threePointAverage hL]
  have hMass (j : J) : (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) j).PosDef := by
    rw [← (hB j).2.1]
    have hp := Matrix.posSemidef_conjTranspose_mul_self (B j)
    rw [(hB j).1.isHermitian.eq] at hp
    exact hp.posDef_iff_isUnit.mpr ((hB j).1.isUnit.mul (hB j).1.isUnit)
  unfold frameMassThreePointAverage
  exact ((hMass _).add (hMass _)|>.add (hMass _)).smul
    (show (0:ℂ) < 1/3 by
      have h : (0:ℂ) ≤ 1/3 := Complex.nonneg_iff.mpr ⟨by norm_num,by norm_num⟩
      exact lt_of_le_of_ne h (by norm_num))

theorem ginibreRingFlagMeanCost_eq_schurCost
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (B : J → M)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b) (A : M) :
    ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A =
      schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A := by
  simp only [ginibreFlagMeanCost,schurFlagRingSchurCost,ginibreRingAmplitudeBlock_gram,
    ginibreRingAmplitude_mass_eq d u Q B hB,ginibreRingAmplitudeActive_gram_eq_blockCovariance d u Q B hB]

theorem ginibreRingAmbientFlagMean_mul_frame (Q : V) (A : M)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A*Q=Q*A :=
  ginibreAmbientFlagMean_mul_frame _ _ _ _ sum_ginibreRingAmplitudeBlock
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hC i).isUnit)

theorem trace_re_ginibreRingAmbientFlagMean_adjoint_mul (Q : V) (A : M)
    (hC : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    let D := ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A
    (Dᴴ*D).trace.re = (1/3)*ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q A :=
  trace_re_ginibreAmbientFlagMean_adjoint_mul _ _ Q A (1/3)
    (fun i ↦ (ginibreRingAmplitudeBlock_posSemidef i).isHermitian)
    (fun i ↦ by simp only [ginibreRingAmplitudeBlock_mul,ite_true])
    (fun i j h ↦ by simp only [ginibreRingAmplitudeBlock_mul,ite_eq_right h])
    (fun i ↦ (ginibreRingAmplitudeActive_posSemidef i).isHermitian)
    (fun i ↦ by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      ginibreRingAmplitudeActive_mul_self (k:=k) i) hC

set_option maxHeartbeats 2500000 in
/-- The special factor is bounded using the actual Schur cost of the frame. -/
theorem ginibreRingSpecialEnvelopeData (hL : 3 ≤ l+1)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (U : Matrix I P ℂ) (B : J → M)
    (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (A : M) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
    let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
    let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    let α := (1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    0 ≤ α ∧ (Dᴴ*D).trace.re ≤ α ∧
      (∀ i, (E i).PosSemidef) ∧ ((1 : Matrix P P ℂ)-∑ i, E i).PosSemidef ∧
      (∀ i, (C i).PosSemidef) ∧ ((1 : Matrix P P ℂ)-∑ i, C i).PosSemidef := by
  intro D E C α
  have hActive (i : J) : (ginibreRingAmplitudeActive (k:=k) i).PosSemidef :=
    ginibreRingAmplitudeActive_posSemidef i
  have hC := ginibreRingAmplitudeActive_gram_posDef hL d u Q B hB
  have hD := trace_re_ginibreProjectedFlagMean_adjoint_mul_le
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A (1/3) hU
    (fun i ↦ (ginibreRingAmplitudeBlock_posSemidef i).isHermitian)
    (fun i ↦ by simp only [ginibreRingAmplitudeBlock_mul,ite_true])
    (fun i j h ↦ by simp only [ginibreRingAmplitudeBlock_mul,ite_eq_right h])
    (fun i ↦ (hActive i).isHermitian)
    (fun i ↦ by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      ginibreRingAmplitudeActive_mul_self (k:=k) i) hC
  rw [ginibreRingFlagMeanCost_eq_schurCost d u Q B hB] at hD
  have hα := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg).1.trans hD
  have hE (i : J) : (E i).PosSemidef :=
    (ginibreRingAmplitudeBlock_posSemidef i).conjTranspose_mul_mul_same U
  have hE' : ((1 : Matrix P P ℂ)-∑ i, E i).PosSemidef := by
    unfold E
    rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_ginibreRingAmplitudeBlock,Matrix.mul_one,hU,sub_self]
    exact Matrix.PosSemidef.zero
  have hB' (i : J) : (C i).PosSemidef :=
    flagComplementCovariance_posSemidef _ Q U (hActive i) (hC i)
  have hSum := one_sub_sum_flagComplementCovariance_posSemidef
    ginibreRingAmplitudeActive Q U hActive (sum_ginibreRingAmplitudeActive hL) hU
  exact ⟨hα,hD,hE,hE',hB',hSum⟩

theorem norm_det_sq_ginibreRingSpecial_le (hL : 3 ≤ l+1) (hk : 0 < k)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (U : Matrix I P ℂ) (B : J → M)
    (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (z : F → ℂ) (A : M) (x y : J → M) {e b : ℝ} (hb : 0 ≤ b)
    (hz : ∀ a, ‖z a‖ ≤ e) (hx : ∀ i a a', ‖x i a a'‖ ≤ b) (hy : ∀ i a a', ‖y i a a'‖ ≤ b) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
    let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
    let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    ‖(ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E C x y).det‖^2 ≤
      (1+2*e^2+(k:ℝ)*b^2)^(2*((k*l)*k)) *
        Real.exp (4*(k:ℝ)*((1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A)) := by
  intro D E C
  obtain ⟨hα,hD,hE,hE',hB',hSum⟩ := ginibreRingSpecialEnvelopeData hL d u Q U B hU hB A
  exact norm_det_sq_ginibreFormalSpecialMatrix_le hk
    (Nat.mul_pos hk (by omega)) D z E C x y hα hb hD hz hE hB' hE' hSum hx hy

/-- A polynomial radial envelope for the special determinant in the redistributed polar integral. -/
theorem norm_det_sq_ginibreRingSpecial_redistributed_le (hL : 3 ≤ l+1) (hk : 0 < k)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R) (Q : V) (U : Matrix I P ℂ) (B : J → M)
    (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (z : F → ℂ) (A : M) (X : J → M) (Y : J → ComplexUnitary F) {e s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ a, ‖z a‖ ≤ e) (hX : ∀ i, ‖X i‖ ≤ s) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
    let E (i : J) := Uᴴ*ginibreRingAmplitudeBlock i*U
    let C (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q U
    ‖(ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E C
      (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)).det‖^2 ≤
      (1+2*e^2+(k:ℝ)*(1+(k:ℝ)*s)^2)^(2*((k*l)*k)) *
        Real.exp (4*(k:ℝ)*((1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A)) := by
  have hk' : 0 ≤ (k:ℝ)*s := by positivity
  refine norm_det_sq_ginibreRingSpecial_le hL hk d u Q U B hU hB z A _ _
    (by linarith only [hk']) hz ?_ ?_
  · intro i a b
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ j : F, ‖X i a j*(Y i).val j b‖ := norm_sum_le _ _
      _ ≤ ∑ _j : F, s := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexUnitary_entry_le_one (Y i) j b)
          |>.trans ((Matrix.norm_entry_le_entrywise_sup_norm (X i)).trans (hX i))
      _ = (k:ℝ)*s := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := by linarith
  · intro i a b
    rw [Matrix.conjTranspose_apply,norm_star]
    exact (norm_complexUnitary_entry_le_one (Y i) b a).trans (by linarith only [hk'])

end NHBandPoisson
