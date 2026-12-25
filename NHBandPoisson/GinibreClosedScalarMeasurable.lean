module

public import NHBandPoisson.GinibreRingClosedScalarMoment

/-! The normalized scalar factor is measurable as a function of the
physical frame, translated radial field, and reconstructed heights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Kronecker

namespace NHBandPoisson

private theorem measurable_matrix_entry_scalar {Ω I J : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix I J ℂ} (hA : Measurable A) (i : I) (j : J) :
    Measurable (fun p ↦ A p i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)

private theorem measurable_matrix_add_scalar {Ω I J : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix I J ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p ↦ A p+B p) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_matrix_entry_scalar hA i j).add (measurable_matrix_entry_scalar hB i j)

private theorem measurable_matrix_sub_scalar {Ω I J : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix I J ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p ↦ A p-B p) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_matrix_entry_scalar hA i j).sub (measurable_matrix_entry_scalar hB i j)

private theorem measurable_matrix_smul_scalar {Ω I J : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix I J ℂ} {r : Ω → ℂ} (hr : Measurable r) (hA : Measurable A) :
    Measurable (fun p ↦ r p • A p) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hr.mul (measurable_matrix_entry_scalar hA i j)

private theorem measurable_matrix_mul_scalar {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype K]
    {A : Ω → Matrix I J ℂ} {B : Ω → Matrix J K ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p ↦ A p*B p) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Finset.measurable_fun_sum _ (fun k _ ↦
      (measurable_matrix_entry_scalar hA i k).mul (measurable_matrix_entry_scalar hB k j))

private theorem measurable_matrix_inv_scalar {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {A : Ω → Matrix I I ℂ} (hA : Measurable A) :
    Measurable (fun p ↦ (A p)⁻¹) := by
  have h : Measurable (fun A : Matrix I I ℂ ↦ A⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact h.comp hA

private theorem measurable_matrix_star_scalar {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : Ω → Matrix I J ℂ} (hA : Measurable A) :
    Measurable (fun p ↦ (A p)ᴴ) := continuous_id.matrix_conjTranspose.measurable.comp hA

private theorem measurable_matrix_submatrix_scalar {Ω I J K L : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {A : Ω → Matrix I J ℂ} (hA : Measurable A) (e : K → I) (f : L → J) :
    Measurable (fun p ↦ (A p).submatrix e f) := (continuous_id.matrix_submatrix e f).measurable.comp hA

private theorem measurable_matrix_fromBlocks_scalar {Ω I J K L : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix I J ℂ} {B : Ω → Matrix I K ℂ} {C : Ω → Matrix L J ℂ} {D : Ω → Matrix L K ℂ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D) :
    Measurable (fun p ↦ Matrix.fromBlocks (A p) (B p) (C p) (D p)) := by
  apply Measurable.of_eval
  rintro (i|i)
  all_goals
    apply Measurable.of_eval
    rintro (j|j)
  exacts [measurable_matrix_entry_scalar hA i j,measurable_matrix_entry_scalar hB i j,
    measurable_matrix_entry_scalar hC i j,measurable_matrix_entry_scalar hD i j]

attribute [local fun_prop] measurable_matrix_mul_scalar measurable_matrix_inv_scalar
  measurable_matrix_star_scalar measurable_matrix_submatrix_scalar

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "I" => J×(F×F)

set_option maxHeartbeats 6800000 in
theorem measurable_ginibreRingAugmented_physical {Ω : Type*} [MeasurableSpace Ω]
    (a : ℂ) {x : Ω → X} {R : Ω → J → M} {Y : Ω → J → U}
    (hx : Measurable x) (hR : Measurable R) (hY : Measurable Y) :
    let g (p : Ω) := ginibrePhysicalFrameBackward (x p)
    let h (p : Ω) := ginibrePhysicalFrameForward (x p)
    Measurable (fun p ↦ ginibreRingUngaugedAugmented (g p) (h p) (R p) (Y p) a) ∧
    Measurable (fun p ↦ ginibreRingGaugedAugmented (g p) (h p) (R p) (Y p) a) := by
  intro g h
  let H (p : Ω) (i : J) := ginibreFramePhysicalPrefix (x p) i
  have hH (i : J) : Measurable (fun p ↦ H p i) := (measurable_ginibreFramePhysicalPrefix i).comp hx
  have hg (i : J) : Measurable (fun p ↦ g p i) := by
    change Measurable (fun p ↦ (H p i)⁻¹*H p ((finRotate (l+1)).symm i))
    fun_prop
  have hh (i : J) : Measurable (fun p ↦ h p i) := by
    change Measurable (fun p ↦ (H p i)⁻¹*H p (finRotate (l+1) i))
    fun_prop
  have hY' (i : J) : Measurable (fun p ↦ (Y p i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp hY)
  have hR' (i : J) : Measurable (fun p ↦ R p i) := (measurable_pi_apply i).comp hR
  have hWeight (i : J) : Measurable (fun p ↦ ginibreLocalSpecialWeight (g p i) (h p i)) := by
    unfold ginibreLocalSpecialWeight ginibreTripleWeight
    exact measurable_matrix_smul_scalar measurable_const (measurable_matrix_add_scalar
      (measurable_matrix_add_scalar (measurable_matrix_mul_scalar (hg i) (measurable_matrix_star_scalar (hg i)))
        measurable_const) (measurable_matrix_mul_scalar (hh i) (measurable_matrix_star_scalar (hh i))))
  have hCov (i : J) : Measurable (fun p ↦ ginibreLocalSpecialEdgeCovariance (g p i) (h p i)) := by
    unfold ginibreLocalSpecialEdgeCovariance
    let G (p : Ω) := h p i*(h p i)ᴴ
    let Z (p : Ω) := Matrix.fromCols (-(g p i)) (G p)
    have hG : Measurable G := by unfold G; fun_prop
    have hZ : Measurable Z := by
      apply Measurable.of_eval
      intro j
      apply Measurable.of_eval
      rintro (r|r)
      · exact ((measurable_pi_apply r).comp ((measurable_pi_apply j).comp (hg i))).neg
      · exact (measurable_pi_apply r).comp ((measurable_pi_apply j).comp hG)
    have hB : Measurable (fun p ↦ Matrix.fromBlocks (1:M) 0 0 (G p)) :=
      (continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).measurable.comp hG
    change Measurable (fun p ↦ (1/3:ℂ) • Matrix.fromBlocks (1:M) 0 0 (G p)-
      (1/9:ℂ) • ((Z p)ᴴ*(ginibreLocalSpecialWeight (g p i) (h p i))⁻¹*Z p))
    exact measurable_matrix_sub_scalar (measurable_matrix_smul_scalar measurable_const hB)
      (measurable_matrix_smul_scalar measurable_const (measurable_matrix_mul_scalar
        (measurable_matrix_mul_scalar (measurable_matrix_star_scalar hZ)
          (measurable_matrix_inv_scalar (hWeight i))) hZ))
  have hTheta (i j : J) : Measurable (fun p ↦ ginibreRingLocalTheta (g p) (h p) i j) := by
    have hL := measurable_matrix_smul_scalar (measurable_const (a:=(1/3:ℂ)))
      (measurable_matrix_mul_scalar (measurable_matrix_inv_scalar (hWeight i)) (hg i))
    have hR := measurable_matrix_smul_scalar (measurable_const (a:=(-1/3:ℂ)))
      (measurable_matrix_mul_scalar (measurable_matrix_inv_scalar (hWeight i))
        (measurable_matrix_mul_scalar (hh i) (measurable_matrix_star_scalar (hh i))))
    unfold ginibreRingLocalTheta ginibreLocalSpecialThetaLeft ginibreLocalSpecialThetaRight
    split_ifs
    · exact measurable_matrix_add_scalar hL hR
    · exact measurable_matrix_add_scalar hL measurable_const
    · exact measurable_matrix_add_scalar measurable_const hR
    · exact measurable_const
  have hRel (i j : J) : Measurable (fun p ↦ ginibreRingRelativeUnitary (Y p) i j) :=
    measurable_matrix_mul_scalar (hY' i) (measurable_matrix_star_scalar (hY' j))
  let L := J×F
  have hFlavors {B : Ω → L → L → M} (hB : ∀ i j, Measurable (fun p ↦ B p i j)) :
      Measurable (fun p ↦ ginibreRingFlavorBlocks (B p)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_matrix_entry_scalar (hB (i.1,i.2.1) (j.1,j.2.1)) i.2.2 j.2.2
  have hDiag {B : Ω → J → M} (hB : ∀ i, Measurable (fun p ↦ B p i)) :
      Measurable (fun p ↦ ginibreRingFlavorDiagonal (B p)) := by
    apply hFlavors
    intro i j
    split_ifs
    · exact hB i.1
    · exact measurable_const
  have hT : Measurable (fun p ↦ ginibreRingThetaMatrix (g p) (h p)) := by
    apply hFlavors
    intro i j
    exact measurable_matrix_smul_scalar (measurable_matrix_entry_scalar (hTheta i.1 j.1) i.2 j.2)
      measurable_const
  have hK : Measurable (fun p ↦ ginibreRingFlavorBlocks (ginibreRingEdgeBlocks (g p) (h p) (Y p))) := by
    apply hFlavors
    intro i j
    let v := finRotate (l+1)
    have h₁ := measurable_matrix_smul_scalar (measurable_matrix_entry_scalar (hCov (v i.1)) (.inl i.2) (.inl j.2))
      (measurable_matrix_star_scalar (hY' (v i.1)))
    have h₂ := measurable_matrix_smul_scalar (measurable_matrix_entry_scalar (hCov i.1) (.inr i.2) (.inr j.2))
      (measurable_matrix_star_scalar (hY' i.1))
    have h₃ := measurable_matrix_smul_scalar (measurable_matrix_entry_scalar (hCov j.1) (.inl i.2) (.inr j.2))
      (measurable_matrix_star_scalar (hY' j.1))
    have h₄ := measurable_matrix_smul_scalar (measurable_matrix_entry_scalar (hCov i.1) (.inr i.2) (.inl j.2))
      (measurable_matrix_star_scalar (hY' i.1))
    unfold ginibreRingEdgeBlocks
    apply measurable_matrix_add_scalar
    · apply measurable_matrix_add_scalar
      · split_ifs
        · exact measurable_matrix_add_scalar h₁ h₂
        · exact measurable_const
      · split_ifs
        · exact h₃
        · exact measurable_const
    · split_ifs
      · exact h₄
      · exact measurable_const
  have hB := hDiag (fun i ↦ measurable_matrix_mul_scalar (hR' i) (hY' i))
  have hU := hDiag hY'
  have hUngauged : Measurable (fun p ↦ ginibreRingUngaugedAugmented (g p) (h p) (R p) (Y p) a) :=
    measurable_matrix_fromBlocks_scalar hB (measurable_matrix_smul_scalar measurable_const hT)
      (measurable_matrix_smul_scalar measurable_const (measurable_matrix_star_scalar hT)) hK
  have hGauged : Measurable (fun p ↦ ginibreRingGaugedAugmented (g p) (h p) (R p) (Y p) a) := by
    simp_rw [ginibreRingGaugedAugmented_eq,ginibreGaugedAugmentedOperator_eq]
    exact measurable_matrix_mul_scalar (measurable_matrix_mul_scalar
      (measurable_matrix_fromBlocks_scalar measurable_const measurable_const measurable_const hU) hUngauged)
      (measurable_matrix_fromBlocks_scalar (measurable_matrix_star_scalar hU) measurable_const
        measurable_const measurable_const)
  exact ⟨hUngauged,hGauged⟩

set_option maxHeartbeats 8000000 in
theorem measurable_ginibreRingClosedScalarNormalized {Ω : Type*} [MeasurableSpace Ω]
    (a : ℂ) (z : F → ℂ) {x : Ω → X} {S : Ω → J → M} {Y : Ω → J → U}
    (hx : Measurable x) (hS : Measurable S) (hY : Measurable Y) :
    Measurable (fun p ↦ ginibreRingClosedScalarNormalized a z (x p) (S p) (Y p)) := by
  let H (p : Ω) (i : J) := ginibreFramePhysicalPrefix (x p) i
  have hH (i : J) : Measurable (fun p ↦ H p i) := (measurable_ginibreFramePhysicalPrefix i).comp hx
  let g (p : Ω) := ginibrePhysicalFrameBackward (x p)
  let h (p : Ω) := ginibrePhysicalFrameForward (x p)
  have hY' (i : J) : Measurable (fun p ↦ (Y p i).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp hY)
  have hS' (i : J) : Measurable (fun p ↦ S p i) := (measurable_pi_apply i).comp hS
  let R (p : Ω) (i : J) := S p i-ginibreRingRadialShift z (Y p) i
  have hR (i : J) : Measurable (fun p ↦ R p i) := by
    have hL : Measurable (fun p ↦ ginibreRingAngularLower (Y p) i) := by
      unfold ginibreRingAngularLower
      apply Measurable.of_eval
      intro u
      apply Measurable.of_eval
      intro v
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact Finset.measurable_fun_sum _ (fun j _ ↦
        (measurable_matrix_entry_scalar (measurable_matrix_star_scalar (hY' j)) u v).const_mul _)
    unfold R ginibreRingRadialShift
    exact measurable_matrix_sub_scalar (hS' i) (measurable_matrix_mul_scalar (measurable_matrix_mul_scalar
      (measurable_matrix_mul_scalar measurable_const (measurable_matrix_inv_scalar hL)) measurable_const)
      (measurable_matrix_star_scalar (hY' i)))
  have hRM : Measurable R := measurable_pi_iff.mpr hR
  obtain ⟨hUngauged,hGauged⟩ := measurable_ginibreRingAugmented_physical a hx hRM hY
  have hFr : Measurable (fun p ↦ ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix (x p))) := by
    unfold ginibreCycleFrameAdjoint
    apply measurable_matrix_submatrix_scalar
    apply measurable_matrix_star_scalar
    apply Measurable.of_eval
    rintro ⟨i,u⟩
    apply Measurable.of_eval
    rintro ⟨j,v⟩
    simp only [Matrix.blockDiagonal_apply,ginibreFrameTensorPhysicalPrefix]
    split_ifs
    · rw [show (fun p ↦ (ginibreFramePhysicalPrefix (x p) _ ⊗ₖ (1:M)) i j)=
        fun p ↦ (ginibreFramePhysicalPrefix (x p) _) i.1 j.1*(1:M) i.2 j.2 from rfl]
      exact (measurable_matrix_entry_scalar (hH _) _ _).mul_const _
    · exact measurable_const
  have hV : Measurable (fun p ↦ ginibreCycleRawPairedNormals l (ginibreFrameTensorPhysicalPrefix (x p))) :=
    measurable_matrix_fromBlocks_scalar (measurable_matrix_mul_scalar hFr measurable_const)
      measurable_const measurable_const
      (measurable_matrix_mul_scalar (measurable_matrix_star_scalar (measurable_matrix_inv_scalar hFr)) measurable_const)
  have hJ := measurable_ginibreFramePhysicalJacobian.comp hx
  have hDet {A : Type} [Fintype A] [DecidableEq A] {B : Ω → Matrix A A ℂ} (hB : Measurable B) :
      Measurable (fun p ↦ (B p).det) := continuous_id.matrix_det.measurable.comp hB
  let e := ginibreCycleModeToRingIndex l (F×F)
  let ee := Equiv.sumCongr e e
  let T (p : Ω) := (ginibreRingUngaugedAugmented (g p) (h p) (R p) (Y p) a).submatrix ee ee
  let V (p : Ω) := ginibreCycleRawPairedNormals l (ginibreFrameTensorPhysicalPrefix (x p))
  have hT : Measurable T := measurable_matrix_submatrix_scalar hUngauged ee ee
  have hV' : Measurable V := hV
  have hNum := hDet (measurable_matrix_mul_scalar
    (measurable_matrix_mul_scalar (measurable_matrix_star_scalar hV') (measurable_matrix_inv_scalar hT)) hV')
  have hDen := hDet (measurable_matrix_mul_scalar (measurable_matrix_star_scalar hV') hV')
  exact ((hJ.pow_const _).mul ((hDet hGauged).div_const _)).mul ((hNum.div hDen).div_const _)

end NHBandPoisson
