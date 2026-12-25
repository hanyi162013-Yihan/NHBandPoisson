module

public import NHBandPoisson.SchurFlagRingCanonicalRotation
public import NHBandPoisson.GinibreComplementBasisInvariance
public import NHBandPoisson.GinibreProjectedFlagReindex

/-! The ordinary and special determinant factorization of Section 10.2 for the ring ensemble. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder BigOperators

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin k ⊕ Fin m
local notation "I" => J × Fin k
local notation "O" => J × Fin n
local notation "P" => Fin (k*l)
local notation "F" => Fin k → ℂ
local notation "Xi" => J × (Fin k × Fin k) → ℂ

def ginibreRingAmplitudeLayout (d : R ≃ Site (k+n) (l+1)) : I ⊕ O ≃ R :=
  ((Equiv.prodSumDistrib J (Fin k) (Fin n)).symm.trans
    ((Equiv.refl J).prodCongr finSumFinEquiv)).trans d.symm

theorem ginibreRingAmplitudeLayout_inl (d : R ≃ Site (k+n) (l+1)) (i : J) (j : Fin k) :
    ginibreRingAmplitudeLayout d (.inl (i,j)) = d.symm (i,Fin.castAdd n j) := by
  rfl

theorem ginibreRingAmplitudeLayout_inr (d : R ≃ Site (k+n) (l+1)) (i : J) (j : Fin n) :
    ginibreRingAmplitudeLayout d (.inr (i,j)) = d.symm (i,Fin.natAdd k j) := by
  rfl

def ginibreRingOrdinaryWeight (i j : J) : ℂ :=
  if Adjacent i j then 1/3 else 0

def ginibreRingAmplitudeBlock (i : J) : Matrix I I ℂ :=
  Matrix.diagonal (fun p ↦ if p.1 = i then 1 else 0)

def ginibreRingAmplitudeActive (i : J) : Matrix I I ℂ :=
  Matrix.diagonal (fun p ↦ ginibreRingOrdinaryWeight i p.1)

theorem ginibreRingBlockScalar_reindex (d : R ≃ Site (k+n) (l+1)) (f : J → ℂ) :
    (Matrix.diagonal (fun r ↦ f (d r).1)).submatrix
      (ginibreRingAmplitudeLayout d) (ginibreRingAmplitudeLayout d) =
    Matrix.fromBlocks (Matrix.diagonal (fun p : I ↦ f p.1)) 0 0
      (Matrix.diagonal (fun p : O ↦ f p.1)) := by
  rw [Matrix.submatrix_diagonal_equiv]
  ext (⟨i,r⟩|⟨i,r⟩) (⟨j,s⟩|⟨j,s⟩) <;>
    simp only [Matrix.diagonal_apply,Function.comp_apply,ginibreRingAmplitudeLayout_inl,
      ginibreRingAmplitudeLayout_inr,d.apply_symm_apply,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]

theorem schurFlagRingNormalizedProjection_blockScalar (d : R ≃ Site (k+n) (l+1)) (i : J) :
    schurFlagRingNormalizedProjection d i =
      Matrix.diagonal (fun r ↦ ginibreRingOrdinaryWeight i (d r).1) := by
  rw [schurFlagRingNormalizedProjection,schurFlagRingActiveProjection_diagonal,← Matrix.diagonal_smul]
  congr 1
  funext r
  by_cases h : Adjacent i (d r).1 <;> simp [ginibreRingOrdinaryWeight,h]

theorem ginibreRingAmplitude_frameSupport
    (d : R ≃ Site (k+n) (l+1)) (Q : Matrix R (Fin k) ℂ)
    (T : J → Matrix (Fin k) (Fin k) ℂ)
    (hT : ∀ i, Q.submatrix (schurFlagRingBlockEmbedding d i) id =
      (flagActiveRows (Fin.castAddEmb n))ᴴ * T i) :
    Q.submatrix (ginibreRingAmplitudeLayout d) id =
      Matrix.fromRows (Q.submatrix (ginibreRingAmplitudeLayout d ∘ Sum.inl) id)
        (0 : Matrix O (Fin k) ℂ) := by
  ext (⟨i,j⟩|⟨i,j⟩) a
  · rfl
  · rw [Matrix.submatrix_apply,ginibreRingAmplitudeLayout_inr,Matrix.fromRows_apply_inr,Matrix.zero_apply]
    change Q (d.symm (i,Fin.natAdd k j)) a = 0
    have h := congrFun (congrFun (hT i) (Fin.natAdd k j)) a
    change Q (d.symm (i,Fin.natAdd k j)) a = _ at h
    rw [h,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    have hne : (Fin.castAddEmb n : Fin k ↪ Fin (k+n)) b ≠ Fin.natAdd k j := by
      change Fin.castAdd n b ≠ Fin.natAdd k j
      intro hb
      have he := congrArg Fin.val hb
      simp only [Fin.val_castAdd,Fin.val_natAdd] at he
      omega
    simp only [Matrix.conjTranspose_apply,flagActiveRows_apply,ite_eq_right hne,star_zero,zero_mul]

private theorem ginibreRingAmplitude_card :
    Fintype.card (Fin k ⊕ P) = Fintype.card I := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.succ_mul]
  rw [Nat.mul_comm l k]
  omega

theorem ginibreRingComplement_card (d : R ≃ Site (k+n) (l+1)) :
    Fintype.card (P ⊕ O) = Fintype.card (Fin m) := by
  have h := Fintype.card_congr d
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site,Nat.mul_add,Nat.succ_mul] at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.succ_mul]
  rw [Nat.mul_comm k l]
  omega

set_option maxHeartbeats 3900000 in
/-- The conditional band determinant has one special factor and a repeated ordinary
factor for each physical block. The special spatial dimension is (k l). -/
theorem det_schurFlagRingGinibreDualityMatrixAt_ordinarySpecial_withFrame
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
    ∃ Q : Matrix I (Fin k) ℂ, ∃ U : Matrix I P ℂ, ∃ B : J → Matrix (Fin k) (Fin k) ℂ,
      (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1 ∧
      (∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, Q (i,a) b = B i a b) ∧
      ∀ (A : Matrix (Fin k) (Fin k) ℂ) (z : F) (ξ : Xi),
      (schurFlagRingGinibreDualityMatrixAt d u A z ξ).det =
        (ginibreProjectedFlagDualMatrix ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
          Q U A z ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ ginibreRingOrdinaryWeight j i) i ξ).det^n := by
  let Q₀ := schurFlagUnitaryColumns u
  let U₀ := schurFlagComplementColumns u
  let E₀ := schurFlagBlockProjection (fun r ↦ (d r).1)
  let Λ₀ := schurFlagRingNormalizedProjection d
  let e := ginibreRingAmplitudeLayout d
  let f : P ⊕ O ≃ Fin m := Fintype.equivOfCardEq (ginibreRingComplement_card d)
  obtain ⟨T,B,hB,hT,hBlock⟩ := exists_schurFlagRingCanonicalRotation d (Fin.castAddEmb n) Q₀ hMass
  let Q₁ := T.val*Q₀
  let U₁ := T.val*U₀
  let Q := Q₁.submatrix (e ∘ Sum.inl) id
  let U₂ := U₁.submatrix e f
  let Q₂ := Q₁.submatrix e id
  have hQ₂ : Q₂ = Matrix.fromRows Q (0 : Matrix O (Fin k) ℂ) :=
    ginibreRingAmplitude_frameSupport d Q₁ B hT
  have hGram : (Matrix.fromCols Q₂ U₂)ᴴ * Matrix.fromCols Q₂ U₂ = 1 := by
    let W := T.val*u.val
    let g : Fin k ⊕ (P ⊕ O) ≃ R := (Equiv.refl (Fin k)).sumCongr f
    have hW : Matrix.fromCols Q₂ U₂ = W.submatrix e g := by
      ext r (a|a)
      · change (T.val*Q₀) (e r) a = _
        simp only [W,Matrix.submatrix_apply]
        rfl
      · change (T.val*U₀) (e r) (f a) = _
        simp only [W,Matrix.submatrix_apply]
        rfl
    rw [hW,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    have h : Wᴴ*W = 1 := by
      unfold W
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc u.valᴴ T.valᴴ,← Matrix.mul_assoc T.valᴴ,
        complexUnitary_conjTranspose_mul T,Matrix.one_mul,complexUnitary_conjTranspose_mul u]
    rw [h,Matrix.submatrix_one_equiv]
  have hQ : Qᴴ*Q = 1 := by
    ext a b
    have h := congrFun (congrFun hGram (.inl a)) (.inl b)
    simp only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols,
      Matrix.fromBlocks_apply₁₁,Matrix.one_apply,Sum.inl.injEq,hQ₂,
      Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.conjTranspose_zero,
      Matrix.fromCols_mul_fromRows,Matrix.zero_mul,add_zero] at h
    exact h
  obtain ⟨U,hU⟩ := exists_schurFlagAmplitudeComplement
    (Fintype.equivOfCardEq (ginibreRingAmplitude_card (l := l) (k := k))) Q hQ
  let U₃ : Matrix (I ⊕ O) (P ⊕ O) ℂ := schurFlagCoordinateComplement U
  have hGram₃ : (Matrix.fromCols Q₂ U₃)ᴴ * Matrix.fromCols Q₂ U₃ = 1 := by
    rw [hQ₂]
    exact schurFlagCoordinateComplement_frameGram Q U hU
  have hE₀ (i : J) : T.val*E₀ i*T.valᴴ = E₀ i := hBlock (fun j ↦ if j=i then 1 else 0)
  have hΛ₀ (i : J) : T.val*Λ₀ i*T.valᴴ = Λ₀ i := by
    dsimp only [Λ₀]
    simp only [schurFlagRingNormalizedProjection_blockScalar]
    exact hBlock (ginibreRingOrdinaryWeight i)
  have hE (i : J) : (E₀ i).submatrix e e =
      Matrix.fromBlocks (ginibreRingAmplitudeBlock i) 0 0
        (Matrix.diagonal (fun p : O ↦ if p.1=i then 1 else 0)) :=
    ginibreRingBlockScalar_reindex d (fun j ↦ if j=i then 1 else 0)
  have hΛ (i : J) : (Λ₀ i).submatrix e e =
      Matrix.fromBlocks (ginibreRingAmplitudeActive i) 0 0
        (Matrix.diagonal (fun p : O ↦ ginibreRingOrdinaryWeight i p.1)) := by
    dsimp only [Λ₀,e]
    rw [schurFlagRingNormalizedProjection_blockScalar]
    exact ginibreRingBlockScalar_reindex d (ginibreRingOrdinaryWeight i)
  have hQB (i : J) (a b : Fin k) : Q (i,a) b = B i a b := by
    change Q₁ (ginibreRingAmplitudeLayout d (.inl (i,a))) b = _
    rw [ginibreRingAmplitudeLayout_inl]
    have h := congrFun (congrFun (hT i) (Fin.castAdd n a)) b
    change Q₁ (d.symm (i,Fin.castAdd n a)) b = _ at h
    rw [h,Matrix.mul_apply]
    let e₀ : Fin k ↪ Fin (k+n) := Fin.castAddEmb n
    change (∑ j, star (flagActiveRows e₀ j (e₀ a)) * B i j b) = _
    simp only [flagActiveRows_apply,e₀.injective.eq_iff,apply_ite,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨Q,U,B,hU,fun i ↦ ⟨(hB i).1,(hB i).2,hQB i⟩,?_⟩
  intro A z ξ
  have hRot := ginibreProjectedFlagDualMatrix_ambientUnitary T E₀ Λ₀ Q₀ U₀ A z ξ
  simp only [hE₀,hΛ₀] at hRot
  change (ginibreProjectedFlagDualMatrix E₀ Λ₀ Q₀ U₀ A z ξ).det = _
  rw [← hRot]
  have hReindex := ginibreProjectedFlagDualMatrix_reindex e f E₀ Λ₀ Q₁ U₁ A z ξ
  have hDet := congrArg Matrix.det hReindex
  rw [Matrix.det_submatrix_equiv_self] at hDet
  change (ginibreProjectedFlagDualMatrix E₀ Λ₀ Q₁ U₁ A z ξ).det = _
  rw [← hDet]
  let E₂ := fun i : J ↦ (E₀ i).submatrix e e
  let Λ₂ := fun i : J ↦ (Λ₀ i).submatrix e e
  let g : I ⊕ O ≃ Fin k ⊕ (P ⊕ O) := e.trans (((Equiv.refl (Fin k)).sumCongr f).symm)
  have hChange := ginibreProjectedFlagDualMatrix_det_sameFrame g E₂ Λ₂ Q₂ U₃ U₂ hGram₃ hGram A z ξ
  change (ginibreProjectedFlagDualMatrix E₂ Λ₂ Q₂ U₂ A z ξ).det = _
  rw [hChange]
  simp only [E₂,Λ₂,hE,hΛ,hQ₂]
  rw [det_ginibreProjectedFlagDualMatrix_blockOrdinary]
  exact congrArg (_ * ·) (prod_ginibreOrdinaryCoordinateMatrix_blockPower z ginibreRingOrdinaryWeight ξ)

theorem det_schurFlagRingGinibreDualityMatrix_ordinarySpecial_withFrame
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
    ∃ Q : Matrix I (Fin k) ℂ, ∃ U : Matrix I P ℂ, ∃ B : J → Matrix (Fin k) (Fin k) ℂ,
      (Matrix.fromCols Q U)ᴴ * Matrix.fromCols Q U = 1 ∧
      (∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, Q (i,a) b = B i a b) ∧
      ∀ (z : F) (v : FlagLowerEntry k → ℂ) (ξ : Xi),
      (schurFlagRingGinibreDualityMatrix d u z v ξ).det =
        (ginibreProjectedFlagDualMatrix ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
          Q U (schurFlagUpperOfSpectral z v) z ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ ginibreRingOrdinaryWeight j i) i ξ).det^n := by
  obtain ⟨Q,U,B,hFrame,hB,hφ⟩ := det_schurFlagRingGinibreDualityMatrixAt_ordinarySpecial_withFrame d u hMass
  exact ⟨Q,U,B,hFrame,hB,fun z v ξ ↦ hφ (schurFlagUpperOfSpectral z v) z ξ⟩

theorem det_schurFlagRingGinibreDualityMatrix_ordinarySpecial
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
    ∃ Q : Matrix I (Fin k) ℂ, ∃ U : Matrix I P ℂ, ∃ B : J → Matrix (Fin k) (Fin k) ℂ,
      (∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, Q (i,a) b = B i a b) ∧
      ∀ (z : F) (v : FlagLowerEntry k → ℂ) (ξ : Xi),
      (schurFlagRingGinibreDualityMatrix d u z v ξ).det =
        (ginibreProjectedFlagDualMatrix ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
          Q U (schurFlagUpperOfSpectral z v) z ξ).det *
        ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ ginibreRingOrdinaryWeight j i) i ξ).det^n := by
  obtain ⟨Q,U,B,_hFrame,hB,hFactors⟩ :=
    det_schurFlagRingGinibreDualityMatrix_ordinarySpecial_withFrame d u hMass
  exact ⟨Q,U,B,hB,hFactors⟩

end NHBandPoisson
