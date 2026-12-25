module

public import NHBandPoisson.CrossoverRankOneExplicitCycleNormals
public import NHBandPoisson.CrossoverRankOnePhysicalRadialIdentity

/-! The physical site compression agrees with the two-normal
border on the scalar gauged site and edge coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => ((X × Fin l) ⊕ X)
local notation "I" => J × X
local notation "S" => I ⊕ I
local notation "B" => J ⊕ J
local notation "U" => Unit ⊕ Unit

theorem crossoverNormalBorderSign_eq_one_of_card_two
    (M N : Type*) [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (hN : Fintype.card N=2) : crossoverNormalBorderSign M N=1 := by
  let P : Matrix (M ⊕ N) M ℂ := Matrix.fromRows 1 0
  let W : Matrix (M ⊕ N) N ℂ := Matrix.fromRows 0 1
  have hU : Matrix.fromCols P W=1 := by
    unfold P W
    rw [Matrix.fromCols_fromRows_eq_fromBlocks,Matrix.fromBlocks_one]
  have hP : Pᴴ*P=1 := by
    unfold P
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
      Matrix.one_mul,Matrix.zero_mul,add_zero]
  have hW : Wᴴ*W=1 := by
    unfold W
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
      Matrix.one_mul,Matrix.zero_mul,zero_add]
  have hUnit : Matrix.fromCols P W∈Matrix.unitaryGroup (M⊕N) ℂ := by rw [hU]; exact (Matrix.unitaryGroup _ _).one_mem
  have h := det_crossoverNormalBorder_compression (1:Matrix (M ⊕ N) (M ⊕ N) ℂ) P W hUnit
  rw [Matrix.mul_one,hP,Matrix.det_one,Matrix.det_fromBlocks_one₁₁,hW,zero_sub,Matrix.det_neg,
    Matrix.det_one,hN] at h
  simpa using h.symm

private theorem crossoverRankOneSiteFlavor_eq_diagonal (y : J → ℝ) :
    (ginibreRingSiteFlavorUnitary (crossoverRankOneAngularFrame y)).val =
      Matrix.diagonal (fun p : I ↦ crossoverRankOneAngularScalar y p.1) := by
  ext ⟨i,x⟩ ⟨j,z⟩
  rw [Subsingleton.elim z x]
  by_cases h : i=j
  · subst j
    simp [ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      crossoverRankOneAngularFrame,crossoverRankOneCircleUnitary,crossoverRankOneAngularScalar,
      crossoverRankOneScalarMatrix]
  · simp [ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      h]

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 2500000 in
theorem exists_crossoverRankOneSiteDeterminant_eq_canonical_border_of_unitary
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (Q₀ : Matrix A (X × Fin l) ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    ∃ (P₀ : Matrix S (Fin 2) ℂ) (Q₁ : Matrix (Fin 2) S ℂ),
      ∀ (R : J → ℂ) (a : ℂ),
        let C := crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y R a)
        (crossoverRankOneLocalBorder b y R a P₀ Q₁).det=C.det ∧
          crossoverRankOneSiteDeterminant b y a Q₀ R =
            ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*C.det := by
  let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
  let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let Y := crossoverRankOneAngularFrame y
  let H := crossoverRankOnePhysicalFrame b
  let N := crossoverRankOneExplicitCycleNormalScale b
  obtain ⟨_,Z,_,hZ⟩ := exists_crossoverRankOnePhysicalCycleNormalComplements b
  have hId := (crossoverRingPhysicalBorder_of_frames g h Y H (crossoverRankOnePhysicalFrame_unit b)
    Q₀ Z N hQ₀ hZ).2.2
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal F
  let z := crossoverRankOneReciprocalNormal F
  let V := (ginibreRingSiteFlavorUnitary Y).val
  let G := crossoverRingUngaugedPhysicalNormals H N
  let L := Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V
  let Rg := Matrix.fromBlocks Vᴴ 0 0 (1:Matrix I I ℂ)
  let E := crossoverRankOneSiteEdgeEquiv l
  let e : J ≃ I :=
    { toFun := fun i ↦ (i,(0,0))
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  let e₀ : Unit ≃ X :=
    { toFun := fun _ ↦ (0,0)
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let e₁ := e₀.sumCongr e₀
  let e₂ : Fin 2 ≃ X⊕X := Fintype.equivOfCardEq (by simp)
  let P₀ := (L*G).submatrix id e₂
  let Q₁ := (Gᴴ*Rg).submatrix e₂ id
  refine ⟨P₀,Q₁,?_⟩
  intro R a C₀
  have hE : E=e.sumCongr e := by ext (i|i) <;> rfl
  have hG : G.submatrix E e₁=crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ (z i:ℂ)) := by
    let t := ginibreCycleModeToRingIndex l X
    let H₀ := ginibreCycleFrameAdjoint l H
    let W : Matrix A X ℂ := ginibreCycleNormalColumns l
    ext (i|i) (j|j)
    · change (H₀*W) (t.symm (i,(0,0))) (0,0)=(v i:ℂ)
      have h := (crossoverRankOnePhysicalCycleNormals_apply b (t.symm (i,(0,0))) (0,0)).1
      rwa [show ginibreCycleModeToRingIndex l X=t from rfl,t.apply_symm_apply] at h
    · rfl
    · rfl
    · change (H₀⁻¹ᴴ*W*N) (t.symm (i,(0,0))) (0,0)=(z i:ℂ)
      have h := (crossoverRankOnePhysicalCycleNormals_apply b (t.symm (i,(0,0))) (0,0)).2
      rwa [show ginibreCycleModeToRingIndex l X=t from rfl,t.apply_symm_apply] at h
  have hV : V.submatrix e e=Matrix.diagonal u := by
    rw [show V=Matrix.diagonal (fun p : I ↦ u p.1) from crossoverRankOneSiteFlavor_eq_diagonal y]
    ext i j
    by_cases h : i=j
    · subst j
      simp [e]
    · have he : e i≠e j := fun he ↦ h (e.injective he)
      rw [Matrix.submatrix_apply,Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ h]
  have hL : L.submatrix E E=Matrix.fromBlocks (1:Matrix J J ℂ) 0 0 (Matrix.diagonal u) := by
    rw [hE]
    ext (i|i) (j|j)
    · change (1:Matrix I I ℂ) (e i) (e j)=(1:Matrix J J ℂ) i j
      exact congrFun (congrFun (Matrix.submatrix_one_equiv e (α:=ℂ)) i) j
    · rfl
    · rfl
    · exact congrFun (congrFun hV i) j
  have hRg : Rg.submatrix E E=Matrix.fromBlocks (Matrix.diagonal u)ᴴ 0 0 (1:Matrix J J ℂ) := by
    rw [hE]
    ext (i|i) (j|j)
    · change Vᴴ (e i) (e j)=(Matrix.diagonal u)ᴴ i j
      rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,← hV]
      rfl
    · rfl
    · rfl
    · change (1:Matrix I I ℂ) (e i) (e j)=(1:Matrix J J ℂ) i j
      exact congrFun (congrFun (Matrix.submatrix_one_equiv e (α:=ℂ)) i) j
  have hP : (L*G).submatrix E e₁=crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*z i) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ E, hL,hG]
    unfold crossoverPairedNormalColumns
    simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have hQ : (Gᴴ*Rg).submatrix e₁ E=(crossoverPairedNormalColumns
      (fun i ↦ u i*v i) (fun i ↦ (z i:ℂ)))ᴴ := by
    have hBlock : Matrix.fromBlocks (Matrix.diagonal u)ᴴ 0 0 (1:Matrix J J ℂ) =
        (Matrix.fromBlocks (Matrix.diagonal u) 0 0 (1:Matrix J J ℂ))ᴴ := by
      simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.conjTranspose_one]
    rw [← Matrix.submatrix_mul_equiv _ _ _ E,← Matrix.conjTranspose_submatrix,hG,hRg,hBlock,← Matrix.conjTranspose_mul]
    unfold crossoverPairedNormalColumns
    simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero,Matrix.conjTranspose_one,Matrix.fromBlocks_multiply,
      Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
    congr 2
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  let D := crossoverRankOneLocalGauged b y R a
  let C := Matrix.fromBlocks D (L*G) (Gᴴ*Rg) (0:Matrix (X⊕X) (X⊕X) ℂ)
  have hC : crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y R a) =
      C.submatrix (E.sumCongr e₁) (E.sumCongr e₁) := by
    unfold crossoverRankOneCanonicalBorder
    dsimp only
    rw [← hP,← hQ]
    ext (i|i) (j|j) <;> rfl
  have hLocal : crossoverRankOneLocalBorder b y R a P₀ Q₁ =
      C.submatrix ((Equiv.refl S).sumCongr e₂) ((Equiv.refl S).sumCongr e₂) := by
    ext (i|i) (j|j) <;> rfl
  refine ⟨?_,?_⟩
  · change (crossoverRankOneLocalBorder b y R a P₀ Q₁).det =
      (crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y R a)).det
    rw [hLocal,hC,Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self]
  change _ = ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    (crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y R a)).det
  have h := hId (fun i ↦ crossoverRankOneScalarMatrix (R i)) a
  change crossoverRankOneSiteDeterminant b y a Q₀ R = _ at h
  rw [← crossoverRankOneLocalGauged_eq_ring b y m hy R a,
    det_ginibreCycleInverseMassMean_crossoverRankOnePhysicalFrame] at h
  have hSign := crossoverNormalBorderSign_eq_one_of_card_two
    ((X × Fin l) ⊕ (X × Fin l)) (X ⊕ X) (by simp)
  rw [hSign,mul_one] at h
  rw [hC,Matrix.det_submatrix_equiv_self]
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_one,crossoverRankOnePhysicalReciprocalJacobian,C,D] using h

theorem exists_crossoverRankOneSiteDeterminant_eq_canonical_border
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    ∃ (Q₀ : Matrix A (X × Fin l) ℂ) (P₀ : Matrix S (Fin 2) ℂ) (Q₁ : Matrix (Fin 2) S ℂ),
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      ∀ (R : J → ℂ) (a : ℂ),
        let C := crossoverRankOneCanonicalBorder b y (crossoverRankOneRegularSiteEdge b y R a)
        (crossoverRankOneLocalBorder b y R a P₀ Q₁).det=C.det ∧
          crossoverRankOneSiteDeterminant b y a Q₀ R =
            ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*C.det := by
  obtain ⟨Q₀,_,hQ₀,_⟩ := exists_crossoverRankOnePhysicalCycleNormalComplements b
  obtain ⟨P₀,Q₁,h⟩ :=
    exists_crossoverRankOneSiteDeterminant_eq_canonical_border_of_unitary b y m hy Q₀ hQ₀
  exact ⟨Q₀,P₀,Q₁,hQ₀,h⟩

end NHBandPoisson
