module

public import NHBandPoisson.GinibreRingAugmentedGauge
public import NHBandPoisson.GinibreRingAugmentedInverse
public import NHBandPoisson.GinibreBlockOperatorNorm

/-! The two-sided unitary gauge is stable in operator norm on a height
tube. This transfers the flat comparison back to the original operator. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

section PairedGauge

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I

theorem norm_ginibreReversePairedGauge_sub_le (T T₀ : M) (P P₀ Q Q₀ : U) :
    ‖P.valᴴ*T*Q.valᴴ-P₀.valᴴ*T₀*Q₀.valᴴ‖≤
      ‖T-T₀‖+‖T₀‖*(‖P.val-P₀.val‖+‖Q.val-Q₀.val‖) := by
  have he : P.valᴴ*T*Q.valᴴ-P₀.valᴴ*T₀*Q₀.valᴴ=
      P.valᴴ*(T-T₀)*Q.valᴴ+(P.valᴴ-P₀.valᴴ)*T₀*Q.valᴴ+P₀.valᴴ*T₀*(Q.valᴴ-Q₀.valᴴ) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hMul (A B : M) (h : U) : ‖A*B*h.valᴴ‖≤‖A‖*‖B‖ := by
    change ‖A*B*(h⁻¹).val‖≤_
    rw [CStarRing.norm_mul_coe_unitary]
    exact norm_mul_le _ _
  have hRight (h : U) (A B : M) : ‖h.valᴴ*A*B‖≤‖A‖*‖B‖ := by
    calc
      _ ≤ ‖h.valᴴ*A‖*‖B‖ := norm_mul_le _ _
      _ = _ := by
        change ‖(h⁻¹).val*A‖*‖B‖=_
        rw [CStarRing.norm_coe_unitary_mul]
  have hCenter : ‖P.valᴴ*(T-T₀)*Q.valᴴ‖=‖T-T₀‖ := by
    change ‖(P⁻¹).val*(T-T₀)*(Q⁻¹).val‖=_
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  rw [he]
  calc
    _ ≤ ‖P.valᴴ*(T-T₀)*Q.valᴴ‖+‖(P.valᴴ-P₀.valᴴ)*T₀*Q.valᴴ‖+
        ‖P₀.valᴴ*T₀*(Q.valᴴ-Q₀.valᴴ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖T-T₀‖+‖P.val-P₀.val‖*‖T₀‖+‖T₀‖*‖Q.val-Q₀.val‖ := by
      rw [hCenter]
      apply add_le_add (add_le_add le_rfl _) _
      · rw [← Matrix.conjTranspose_sub]
        exact (hMul _ _ Q).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
      · rw [← Matrix.conjTranspose_sub]
        exact (hRight P₀ _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    _ = _ := by ring

def ginibreAugmentedLeftUnitary (v : U) : ComplexUnitary (I⊕I) := by
  let P : Matrix (I⊕I) (I⊕I) ℂ := Matrix.fromBlocks (1:M) 0 0 v.val
  refine ⟨P,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change Pᴴ*P=1
  simp only [P,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_one,
    complexUnitary_conjTranspose_mul,Matrix.fromBlocks_one]

def ginibreAugmentedRightUnitary (v : U) : ComplexUnitary (I⊕I) := by
  let Q : Matrix (I⊕I) (I⊕I) ℂ := Matrix.fromBlocks v.valᴴ 0 0 (1:M)
  refine ⟨Q,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change Qᴴ*Q=1
  simp only [Q,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,Matrix.mul_one,complexUnitary_mul_conjTranspose,Matrix.fromBlocks_one]

variable [Nonempty I]

theorem norm_ginibreAugmentedGaugeUnitary_sub_le (v v₀ : U) :
    ‖(ginibreAugmentedLeftUnitary v).val-(ginibreAugmentedLeftUnitary v₀).val‖≤‖v.val-v₀.val‖ ∧
      ‖(ginibreAugmentedRightUnitary v).val-(ginibreAugmentedRightUnitary v₀).val‖≤‖v.val-v₀.val‖ := by
  have hL : (ginibreAugmentedLeftUnitary v).val-(ginibreAugmentedLeftUnitary v₀).val=
      Matrix.fromBlocks (0:M) 0 0 (v.val-v₀.val) := by
    ext (i|i) (j|j) <;> simp [ginibreAugmentedLeftUnitary]
  have hR : (ginibreAugmentedRightUnitary v).val-(ginibreAugmentedRightUnitary v₀).val=
      Matrix.fromBlocks (v.val-v₀.val)ᴴ 0 0 (0:M) := by
    ext (i|i) (j|j) <;> simp [ginibreAugmentedRightUnitary,Matrix.conjTranspose_sub]
  rw [hL,hR]
  exact ⟨by simpa using l2_norm_ginibreFromBlocks_le (0:M) 0 0 (v.val-v₀.val),
    by simpa only [norm_zero,add_zero,Matrix.l2_opNorm_conjTranspose] using
      l2_norm_ginibreFromBlocks_le (v.val-v₀.val)ᴴ 0 0 (0:M)⟩

end PairedGauge

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "I" => J×(F×F)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibreRingGaugedAugmented_flat_constant_eq (a : ℂ) (u : U) :
    ginibreRingGaugedAugmented (fun _ : J ↦ (1:M)) (fun _ ↦ 1)
      (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ u) a=ginibreRingGaugedAugmentedFlat l k a := by
  let e := ginibreRingAugmentedTensorEquiv l k
  let A := ginibreRingGaugedAugmented (fun _ : J ↦ (1:M)) (fun _ ↦ 1)
    (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ u) a
  let B := ginibreRingGaugedAugmentedFlat l k a
  have h : A.submatrix e e=B.submatrix e e :=
    (ginibreRingGaugedAugmented_flat a u).trans (ginibreRingGaugedAugmented_flat a (1:U)).symm
  ext i j
  have he := congrArg (fun C : Matrix _ _ ℂ ↦ C (e.symm i) (e.symm j)) h
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using he

theorem ginibreRingUngaugedAugmented_eq_reversePairedGauge (g h R : J → M) (u : J → U) (a : ℂ) :
    let V := ginibreRingSiteFlavorUnitary u
    let P := ginibreAugmentedLeftUnitary V
    let Q := ginibreAugmentedRightUnitary V
    ginibreRingUngaugedAugmented g h R u a=P.valᴴ*ginibreRingGaugedAugmented g h R u a*Q.valᴴ := by
  intro V P Q
  have hGu : ginibreRingGaugedAugmented g h R u a=P.val*ginibreRingUngaugedAugmented g h R u a*Q.val := by
    rw [ginibreRingGaugedAugmented_eq,ginibreGaugedAugmentedOperator_eq]
    rfl
  rw [hGu]
  rw [← Matrix.mul_assoc P.valᴴ,← Matrix.mul_assoc P.valᴴ,
    complexUnitary_conjTranspose_mul,Matrix.one_mul,Matrix.mul_assoc,
    complexUnitary_mul_conjTranspose,Matrix.mul_one]

theorem norm_ginibreRingSiteFlavorUnitary_sub_constant_le (u : J → U) (u₀ : U) {t : ℝ}
    (ht : 0≤t) (hu : ∀ i, ‖(u i).val-u₀.val‖≤t) :
    ‖(ginibreRingSiteFlavorUnitary u).val-(ginibreRingSiteFlavorUnitary (fun _ : J ↦ u₀)).val‖≤
      (k:ℝ)^2*t := by
  let A := (ginibreRingSiteFlavorUnitary u).val-(ginibreRingSiteFlavorUnitary (fun _ : J ↦ u₀)).val
  have he (i j : I) : A i j=if i.1=j.1 ∧ i.2.1=j.2.1 then ((u i.1).val-u₀.val) i.2.2 j.2.2 else 0 := by
    simp only [A,ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      Matrix.sub_apply,Matrix.ite_apply,Matrix.zero_apply,Prod.mk.injEq]
    split_ifs <;> simp
  have hBand : ginibreBandedWithin (fun i j : I ↦ cyclicBlockDistance i.1 j.1) 0 A := by
    intro i j h
    rw [he,ite_eq_right]
    intro hh
    change 0<cyclicBlockDistance i.1 j.1 at h
    rw [hh.1,cyclicBlockDistance_self] at h
    omega
  have hPt (i j : I) : ‖A i j‖≤t := by
    rw [he]
    split_ifs
    · exact (norm_entry_le_ginibreL2OperatorNorm ((u i.1).val-u₀.val) _ _).trans (hu i.1)
    · simpa only [norm_zero] using ht
  have hA := l2_norm_ginibrePeriodicBand_le A hBand ht hPt
  simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using hA

theorem norm_ginibreRingUngaugedAugmented_sub_flat_le (hk : 0<k) (g h R : J → M) (u : J → U)
    (u₀ : U) (a : ℂ) {δ t : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2)
    (ht : 0≤t) (hu : ∀ i, ‖(u i).val-u₀.val‖≤t) :
    let T₀ := ginibreRingUngaugedAugmented (fun _ : J ↦ (1:M)) (fun _ ↦ 1)
      (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ u₀) a
    ‖ginibreRingUngaugedAugmented g h R u a-T₀‖≤
      ‖ginibreRingGaugedAugmented g h R u a-ginibreRingGaugedAugmentedFlat l k a‖+6*(k:ℝ)^2*t := by
  intro T₀
  let : Nonempty F := ⟨⟨0,hk⟩⟩
  let V := ginibreRingSiteFlavorUnitary u
  let V₀ := ginibreRingSiteFlavorUnitary (fun _ : J ↦ u₀)
  let P := ginibreAugmentedLeftUnitary V
  let Q := ginibreAugmentedRightUnitary V
  let P₀ := ginibreAugmentedLeftUnitary V₀
  let Q₀ := ginibreAugmentedRightUnitary V₀
  let A := ginibreRingGaugedAugmented g h R u a
  let A₀ := ginibreRingGaugedAugmentedFlat l k a
  have hT : ginibreRingUngaugedAugmented g h R u a=P.valᴴ*A*Q.valᴴ :=
    ginibreRingUngaugedAugmented_eq_reversePairedGauge g h R u a
  have hT₀ : T₀=P₀.valᴴ*A₀*Q₀.valᴴ := by
    unfold T₀
    rw [ginibreRingUngaugedAugmented_eq_reversePairedGauge,ginibreRingGaugedAugmented_flat_constant_eq]
  have hV : ‖V.val-V₀.val‖≤(k:ℝ)^2*t := norm_ginibreRingSiteFlavorUnitary_sub_constant_le u u₀ ht hu
  obtain ⟨hP,hQ⟩ := norm_ginibreAugmentedGaugeUnitary_sub_le V V₀
  have hA₀ : ‖A₀‖≤3 := (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat a hδ ha).2.1
  rw [hT,hT₀]
  refine (norm_ginibreReversePairedGauge_sub_le A A₀ P P₀ Q Q₀).trans ?_
  calc
    _ ≤ ‖A-A₀‖+3*((k:ℝ)^2*t+(k:ℝ)^2*t) := by
      gcongr
      · exact hP.trans hV
      · exact hQ.trans hV
    _ = _ := by ring

theorem norm_ginibreRingUngaugedAugmented_inverse_eq_gauged (g h R : J → M) (u : J → U) (a : ℂ) :
    ‖(ginibreRingUngaugedAugmented g h R u a)⁻¹‖=‖(ginibreRingGaugedAugmented g h R u a)⁻¹‖ := by
  let P := ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary u)
  let Q := ginibreAugmentedRightUnitary (ginibreRingSiteFlavorUnitary u)
  have hP : (P.valᴴ)⁻¹=P.val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul P)
  have hQ : (Q.valᴴ)⁻¹=Q.val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul Q)
  rw [ginibreRingUngaugedAugmented_eq_reversePairedGauge]
  change ‖(P.valᴴ*ginibreRingGaugedAugmented g h R u a*Q.valᴴ)⁻¹‖=_
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hP,hQ,CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_mul_coe_unitary]

end NHBandPoisson
