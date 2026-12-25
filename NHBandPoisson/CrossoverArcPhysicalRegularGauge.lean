module

public import NHBandPoisson.CrossoverArcPhysicalRingMoment
public import NHBandPoisson.CrossoverRankOneMixedCanonicalBridge

/-! The centered angular gauge carries the actual weighted companion
determinant to the same site/edge base as the regular reference law. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "X" => F×F
local notation "K" => X×Fin l
local notation "A" => K⊕X
local notation "I" => J×X
local notation "S" => J⊕J
local notation "M" => Matrix F F ℂ
local notation "Prev" => Equiv.symm (finRotate (l+1))

private theorem arc_schurHeight_ratio (b : J→ℝ) (i j : J) :
    (crossoverRankOneSchurHeights b i)⁻¹*crossoverRankOneSchurHeights b j=
      crossoverRankOneScalarMatrix ((Real.sqrt (crossoverRankOnePhysicalMass b j)/
        Real.sqrt (crossoverRankOnePhysicalMass b i):ℝ):ℂ) := by
  unfold crossoverRankOneSchurHeights crossoverRankOneScalarMatrix
  rw [ginibreMatrix_inv_smul_one_finOne,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

private theorem arc_schurHeight_next (b : J→ℝ) (hb : (∑ i,b i)=0) (i : J) :
    (crossoverRankOneSchurHeights b i)⁻¹*crossoverRankOneSchurHeights b (finRotate (l+1) i)=
      crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ) := by
  rw [arc_schurHeight_ratio,← Real.sqrt_div (crossoverRankOnePhysicalMass_pos _ _).le,
    crossoverRankOnePhysicalMass_ratio b hb i,← Real.exp_half]

private theorem arc_schurHeight_prev (b : J→ℝ) (hb : (∑ i,b i)=0) (i : J) :
    (crossoverRankOneSchurHeights b i)⁻¹*crossoverRankOneSchurHeights b (Prev i)=
      crossoverRankOneScalarMatrix (Real.exp (-b (Prev i)/2):ℂ) := by
  have h := crossoverRankOnePhysicalMass_ratio b hb (Prev i)
  rw [Equiv.apply_symm_apply] at h
  rw [arc_schurHeight_ratio,← Real.sqrt_div (crossoverRankOnePhysicalMass_pos _ _).le,
    ← inv_div,h,← Real.exp_neg,← Real.exp_half]

def crossoverArcCanonicalWeightedBorder (b y : J→ℝ) (g : J→ℂ)
    (D : Matrix S S ℂ) (Z : Matrix J J ℂ) : Matrix (S⊕(Unit⊕Unit)) (S⊕(Unit⊕Unit)) ℂ :=
  let u := crossoverRankOneAngularScalar y
  let L := Matrix.diagonal (Sum.elim (fun _ : J ↦ 1) u)
  let R := Matrix.diagonal (Sum.elim (star ∘ u) (fun _ : J ↦ 1))
  let v := crossoverRankOnePositiveNormal (crossoverRankOnePhysicalMass b)
  let w := crossoverRankOneReciprocalNormal (crossoverRankOnePhysicalMass b)
  let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(w i:ℂ))
  let Q := crossoverPairedNormalColumns (fun i ↦ u i*(g i*(v i:ℂ))) (fun i ↦ (w i:ℂ))
  Matrix.fromBlocks (D+L*ginibreResidualOffDiagonal Z*R) P Qᴴ 0

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 6100000 in
theorem crossoverArcPhysicalCompanionSpecial_eq_canonicalWeightedBorder
    (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (a g : J→ℂ) (w : ℂ) (r : J→ℂ) :
    let H := crossoverRankOneSchurHeights b
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let e := ginibreCycleModeToRingIndex l X
    let ϕ := e.trans (crossoverArcRankOneFlavorLayout l)
    let e₀ := (crossoverRankOneModeSiteEquiv l).symm
    let Z := ((crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+w*g i)).submatrix ϕ ϕ*
      crossoverRankOneModeStaircase b).submatrix e₀ e₀
    let D := crossoverRankOneRegularSiteEdge b y r 0
    crossoverArcPhysicalCompanionSpecial b a g w (fun i ↦ crossoverRankOneScalarMatrix (r i))
      (crossoverRankOneAngularFrame y)=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverNormalBorderSign (K⊕K) (X⊕X)*(crossoverArcCanonicalWeightedBorder b y g D Z).det) := by
  intro H Q e ϕ e₀ Z D
  let E := e₀.sumCongr e₀
  let f : Unit≃X :=
    { toFun := fun _ ↦ (0,0)
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let F' := f.sumCongr f
  let τ := e₀.trans e
  have hτ (i : J) : τ i=(i,(0,0)) := by
    apply Prod.ext
    · exact (crossoverRankOneModeSiteEquiv l).apply_symm_apply i
    · exact Subsingleton.elim _ _
  let g₀ (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b (Prev i)/2):ℂ)
  let h₀ (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let Y := crossoverRankOneAngularFrame y
  let Xr (i : J) := crossoverRankOneScalarMatrix (r i)
  let W := ginibreRingUngaugedAugmented g₀ h₀ Xr Y 0
  let W₀ := W.submatrix (e.sumCongr e) (e.sumCongr e)
  let H₀ := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  let N₀ := Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*(H₀*v)
  let N₁ := H₀⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
  let G : Matrix (A⊕A) (X⊕X) ℂ := Matrix.fromBlocks N₀ 0 0 N₁
  let Z₀ := (crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+w*g i)).submatrix ϕ ϕ*
    crossoverRankOneModeStaircase b
  let B := ginibreResidualOffDiagonal Z₀
  have hG₀ : (fun i : J ↦ (H i)⁻¹*H (Prev i))=g₀ := funext (arc_schurHeight_prev b hb)
  have hH₀ : (fun i : J ↦ (H i)⁻¹*H (finRotate (l+1) i))=h₀ := funext (arc_schurHeight_next b hb)
  have hW₀ : W₀=Matrix.fromBlocks ((ginibreRingFlavorDiagonal (fun i ↦ Xr i*(Y i).val)).submatrix e e)
      0 0 ((ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g₀ h₀ Y)).submatrix e e) := by
    unfold W₀ W ginibreRingUngaugedAugmented
    rw [ginibreScalarAugmentedOperator_submatrix]
    simp [ginibreScalarAugmentedOperator]
  unfold crossoverArcPhysicalCompanionSpecial
  change _*(crossoverNormalBorderSign (K⊕K) (X⊕X)*
    (Matrix.fromBlocks
      (Matrix.fromBlocks ((ginibreRingFlavorDiagonal (fun i ↦ Xr i*(Y i).val)).submatrix e e) 0 0
        ((ginibreRingFlavorBlocks (ginibreRingEdgeBlocks
          (fun i ↦ (H i)⁻¹*H (Prev i)) (fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) Y)).submatrix e e)+B)
      G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det)=_
  rw [hG₀,hH₀,← hW₀]
  congr 2
  let u := crossoverRankOneAngularScalar y
  let L := Matrix.diagonal (Sum.elim (fun _ : J ↦ 1) u)
  let R := Matrix.diagonal (Sum.elim (star ∘ u) (fun _ : J ↦ 1))
  let v₀ := crossoverRankOnePositiveNormal (crossoverRankOnePhysicalMass b)
  let w₀ := crossoverRankOneReciprocalNormal (crossoverRankOnePhysicalMass b)
  let P := crossoverPairedNormalColumns (fun i ↦ g i*(v₀ i:ℂ)) (fun i ↦ (w₀ i:ℂ))
  have hNormal : G.submatrix E F'=P := by
    ext (i|i) (j|j)
    · change (Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*(H₀*v)) (e₀ i) (0,0)=g i*(v₀ i:ℂ)
      rw [Matrix.diagonal_mul,Function.comp_apply,(crossoverRankOneModeSiteEquiv l).apply_symm_apply]
      congr 1
      have hs := (crossoverRankOnePhysicalCycleNormals_apply b (e₀ i) (0,0)).1
      change (H₀*v) (e₀ i) (0,0)=(v₀ (τ i).1:ℂ) at hs
      rwa [hτ] at hs
    · rfl
    · rfl
    · change N₁ (e₀ i) (0,0)=(w₀ i:ℂ)
      have hs := (crossoverRankOnePhysicalCycleNormals_apply b (e₀ i) (0,0)).2
      change N₁ (e₀ i) (0,0)=(w₀ (τ i).1:ℂ) at hs
      rwa [hτ] at hs
  have hSource : B.submatrix E E=ginibreResidualOffDiagonal Z := by
    ext (i|i) (j|j) <;> rfl
  have hV : (ginibreRingSiteFlavorUnitary Y).val.submatrix τ τ=Matrix.diagonal u := by
    ext i j
    simp only [Y,u,ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      Matrix.submatrix_apply,hτ]
    by_cases hij : i=j
    · subst j
      simp [crossoverRankOneAngularFrame,crossoverRankOneAngularScalar,crossoverRankOneCircleUnitary,
        crossoverRankOneScalarMatrix]
    · simp [hij]
  let E₁ := τ.sumCongr τ
  have hBase : L*(W₀.submatrix E E)*R=D := by
    rw [show W₀.submatrix E E=W.submatrix E₁ E₁ by ext (i|i) (j|j) <;> rfl]
    have hGauge := ginibreRingGaugedAugmented_eq g₀ h₀ Xr Y 0
    rw [ginibreGaugedAugmentedOperator_eq] at hGauge
    have hEq : (ginibreRingGaugedAugmented g₀ h₀ Xr Y 0).submatrix E₁ E₁=L*(W.submatrix E₁ E₁)*R := by
      rw [hGauge,← Matrix.submatrix_mul_equiv _ _ _ E₁,← Matrix.submatrix_mul_equiv _ _ _ E₁]
      let V := (ginibreRingSiteFlavorUnitary Y).val
      have hI : (1:Matrix I I ℂ).submatrix τ τ=1 := Matrix.submatrix_one_equiv τ
      have hLeft : (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V).submatrix E₁ E₁=
          Matrix.fromBlocks (1:Matrix J J ℂ) 0 0 (Matrix.diagonal u) := by
        ext (i|i) (j|j)
        · exact congrFun (congrFun hI i) j
        · rfl
        · rfl
        · exact congrFun (congrFun hV i) j
      have hV' := congrArg Matrix.conjTranspose hV
      rw [Matrix.conjTranspose_submatrix,Matrix.diagonal_conjTranspose] at hV'
      have hRight : (Matrix.fromBlocks Vᴴ 0 0 (1:Matrix I I ℂ)).submatrix E₁ E₁=
          Matrix.fromBlocks (Matrix.diagonal (star ∘ u)) 0 0 (1:Matrix J J ℂ) := by
        ext (i|i) (j|j)
        · exact congrFun (congrFun hV' i) j
        · rfl
        · rfl
        · exact congrFun (congrFun hI i) j
      have hLeft' : Matrix.fromBlocks (1:Matrix J J ℂ) 0 0 (Matrix.diagonal u)=L := by
        rw [← Matrix.diagonal_one,Matrix.fromBlocks_diagonal]
      have hRight' : Matrix.fromBlocks (Matrix.diagonal (star ∘ u)) 0 0 (1:Matrix J J ℂ)=R := by
        rw [← Matrix.diagonal_one,Matrix.fromBlocks_diagonal]
      rw [hLeft,hRight,hLeft',hRight']
      rfl
    rw [← hEq]
    unfold D crossoverRankOneRegularSiteEdge
    rw [crossoverRankOneLocalGauged_eq_ring b y m hy]
    have he : E₁=crossoverRankOneSiteEdgeEquiv l := by
      ext (i|i)
      · change Sum.inl (τ i)=Sum.inl (i,(0,0))
        rw [hτ]
      · change Sum.inr (τ i)=Sum.inr (i,(0,0))
        rw [hτ]
    rw [he]
  have hGaugeDet : L.det*R.det=1 := by
    rw [Matrix.det_diagonal,Matrix.det_diagonal,Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,mul_one,Function.comp_apply]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_crossoverRankOneAngularScalar]
    norm_num
  have hPoly := crossoverBorderedSourcePolynomial_submatrix W₀ B G Gᴴ E F'
  rw [← Matrix.conjTranspose_submatrix,hNormal,hSource] at hPoly
  have hGauge := crossoverBorderedSourcePolynomial_gauge L R (W₀.submatrix E E)
    (ginibreResidualOffDiagonal Z) P Pᴴ
  rw [hBase,hGaugeDet,Polynomial.C_1,one_mul] at hGauge
  have hLeft : L*P=crossoverPairedNormalColumns (fun i ↦ g i*(v₀ i:ℂ)) (fun i ↦ u i*(w₀ i:ℂ)) := by
    ext (i|i) (j|j) <;> simp [L,P,crossoverPairedNormalColumns,Matrix.diagonal_mul]
  have hRight : Pᴴ*R=(crossoverPairedNormalColumns (fun i ↦ u i*(g i*(v₀ i:ℂ))) (fun i ↦ (w₀ i:ℂ)))ᴴ := by
    ext (i|i) (j|j) <;> simp [R,P,crossoverPairedNormalColumns,Matrix.mul_diagonal,star_mul',mul_comm]
  rw [hLeft,hRight] at hGauge
  have h := congrArg (Polynomial.eval 1) (hPoly.symm.trans hGauge.symm)
  simp only [eval_crossoverBorderedSourcePolynomial,one_smul] at h
  exact h

end NHBandPoisson
