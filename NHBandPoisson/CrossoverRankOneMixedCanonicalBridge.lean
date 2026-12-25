module

public import NHBandPoisson.CrossoverRankOneMixedPhysicalBorder
public import NHBandPoisson.CrossoverRankOneCanonicalGrade

/-! The physical mixed Schur determinant evaluates the regular
bordered polynomial with the weighted staircase in its source. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K⊕X
local notation "I" => J×X
local notation "S" => J⊕J
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 2500000 in
theorem crossoverRankOneMixedSiteDeterminant_eq_canonicalSourcePolynomial
    (x : Fin l→ℝ) (y : J→ℝ) (m : ℤ) (hy : (∑ j,y j)=2*Real.pi*(m:ℝ))
    (Q : Matrix A K ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ j,x j)
    Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ →
    ∀ (R : J→ℂ) (a z : ℂ),
      let D := crossoverRankOneRegularSiteEdge b y R a
      crossoverRankOneMixedSiteDeterminant b y a z Q R=
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
          (crossoverNormalBorderSign (K⊕K) (X⊕X)*
            (crossoverRankOneCanonicalSourcePolynomial b y D
              (crossoverRankOneGaugedCutStaircase x y (z-a))).eval 1) := by
  intro b hQ R a z D
  let e := ginibreCycleModeToRingIndex l X
  let e₀ := (crossoverRankOneModeSiteEquiv l).symm
  let E := e₀.sumCongr e₀
  let e₁ : Unit≃X :=
    { toFun := fun _ ↦ (0,0)
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let F := e₁.sumCongr e₁
  let τ := e₀.trans e
  have hτ (i : J) : τ i=(i,(0,0)) := by
    apply Prod.ext
    · exact (crossoverRankOneModeSiteEquiv l).apply_symm_apply i
    · exact Subsingleton.elim _ _
  let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
  let Y := crossoverRankOneAngularFrame y
  let rs (i : J) := crossoverRankOneScalarMatrix (R i)
  let T := ginibreRingUngaugedAugmented g h rs Y a
  let T₀ := T.submatrix (e.sumCongr e) (e.sumCongr e)
  let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  let P := H*v
  let W := H⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
  let C := (Matrix.fromBlocks P 0 0 W : Matrix (A⊕A) (X⊕X) ℂ)
  let B := ginibreResidualOffDiagonal ((z-a) • crossoverRankOneModeStaircase b)
  have hMode :
      crossoverRankOneMixedSiteDeterminant b y a z Q R=
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
          (crossoverNormalBorderSign (K⊕K) (X⊕X)*
            (crossoverBorderedSourcePolynomial T₀ B C Cᴴ).eval 1) := by
    rw [eval_crossoverBorderedSourcePolynomial,one_smul]
    have hEq := crossoverRankOneMixedSiteDeterminant_eq_staircase_border b y Q hQ R a z
    let B₀ := ginibreRingFlavorDiagonal (fun i ↦ rs i*(Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let Λ := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    have hT : T₀=ginibreScalarAugmentedOperator (B₀.submatrix e e)
        (Θ.submatrix e e) (Λ.submatrix e e) a :=
      ginibreScalarAugmentedOperator_submatrix B₀ Θ Λ a e
    rw [hT]
    exact hEq
  let u := crossoverRankOneAngularScalar y
  let L := Matrix.diagonal (Sum.elim (fun _ : J ↦ (1:ℂ)) u)
  let R₀ := Matrix.diagonal (Sum.elim (star ∘ u) (fun _ : J ↦ (1:ℂ)))
  let φ := crossoverRankOnePhysicalMass b
  let v₀ := crossoverRankOnePositiveNormal φ
  let w₀ := crossoverRankOneReciprocalNormal φ
  let P₀ := crossoverPairedNormalColumns (fun i ↦ (v₀ i:ℂ)) (fun i ↦ (w₀ i:ℂ))
  let P₁ := crossoverPairedNormalColumns (fun i ↦ (v₀ i:ℂ)) (fun i ↦ u i*w₀ i)
  let W₁ := crossoverPairedNormalColumns (fun i ↦ u i*v₀ i) (fun i ↦ (w₀ i:ℂ))
  have hNormal : C.submatrix E F=P₀ := by
    ext (i|i) (j|j)
    · change P (e₀ i) (0,0)=(v₀ i:ℂ)
      have H₀ := (crossoverRankOnePhysicalCycleNormals_apply b (e₀ i) (0,0)).1
      change P (e₀ i) (0,0)=(v₀ (τ i).1:ℂ) at H₀
      rwa [hτ] at H₀
    · rfl
    · rfl
    · change W (e₀ i) (0,0)=(w₀ i:ℂ)
      have H₀ := (crossoverRankOnePhysicalCycleNormals_apply b (e₀ i) (0,0)).2
      change W (e₀ i) (0,0)=(w₀ (τ i).1:ℂ) at H₀
      rwa [hτ] at H₀
  have hL : L*P₀=P₁ := by
    ext (i|i) (j|j) <;> simp [L,P₀,P₁,crossoverPairedNormalColumns,Matrix.diagonal_mul]
  have hU : P₀ᴴ*R₀=W₁ᴴ := by
    ext (i|i) (j|j) <;> simp [R₀,P₀,W₁,crossoverPairedNormalColumns,Matrix.mul_diagonal,star_mul',mul_comm]
  have hSource :
      L*(B.submatrix E E)*R₀=crossoverRankOneGaugedCutStaircase x y (z-a) := by
    have hK : (z-a) • crossoverRankOneModeStaircase b=
        (crossoverRankOneCutStaircase x (z-a)).submatrix (crossoverRankOneModeSiteEquiv l)
          (crossoverRankOneModeSiteEquiv l) := smul_crossoverRankOneModeStaircase_eq_cut x _
    have hE : B.submatrix E E=ginibreResidualOffDiagonal (crossoverRankOneCutStaircase x (z-a)) := by
      unfold B
      rw [hK]
      ext (i|i) (j|j) <;>
        simp [ginibreResidualOffDiagonal,E,e₀,Matrix.conjTranspose_apply]
    rw [hE]
    rfl
  let V := (ginibreRingSiteFlavorUnitary Y).val
  have hV : V.submatrix τ τ=Matrix.diagonal u := by
    ext i j
    simp only [V,ginibreRingSiteFlavorUnitary,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,
      Matrix.submatrix_apply,hτ]
    by_cases hij : i=j
    · subst j
      simp [Y,u,crossoverRankOneAngularFrame,crossoverRankOneAngularScalar,crossoverRankOneCircleUnitary,
        crossoverRankOneScalarMatrix]
    · simp [hij]
  let E₁ := τ.sumCongr τ
  have hBase : L*(T₀.submatrix E E)*R₀=D := by
    rw [show T₀.submatrix E E=T.submatrix E₁ E₁ by
      ext (i|i) (j|j) <;> rfl]
    have hGauge := ginibreRingGaugedAugmented_eq g h rs Y a
    rw [ginibreGaugedAugmentedOperator_eq] at hGauge
    have hEq : (ginibreRingGaugedAugmented g h rs Y a).submatrix E₁ E₁=
        L*(T.submatrix E₁ E₁)*R₀ := by
      rw [hGauge,← Matrix.submatrix_mul_equiv _ _ _ E₁,← Matrix.submatrix_mul_equiv _ _ _ E₁]
      have hLeft : (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V).submatrix E₁ E₁=L := by
        have hBlocks : (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V).submatrix E₁ E₁=
            Matrix.fromBlocks (1:Matrix J J ℂ) 0 0 (Matrix.diagonal u) := by
          ext (i|i) (j|j)
          · change (1:Matrix I I ℂ) (τ i) (τ j)=(1:Matrix J J ℂ) i j
            exact congrFun (congrFun (Matrix.submatrix_one_equiv τ (α:=ℂ)) i) j
          · rfl
          · rfl
          · change V (τ i) (τ j)=Matrix.diagonal u i j
            exact congrFun (congrFun hV i) j
        rw [hBlocks,← Matrix.diagonal_one,Matrix.fromBlocks_diagonal]
      have hRight : (Matrix.fromBlocks Vᴴ 0 0 (1:Matrix I I ℂ)).submatrix E₁ E₁=R₀ := by
        have hV' := congrArg Matrix.conjTranspose hV
        rw [Matrix.conjTranspose_submatrix,Matrix.diagonal_conjTranspose] at hV'
        have hBlocks : (Matrix.fromBlocks Vᴴ 0 0 (1:Matrix I I ℂ)).submatrix E₁ E₁=
            Matrix.fromBlocks (Matrix.diagonal (star ∘ u)) 0 0 (1:Matrix J J ℂ) := by
          ext (i|i) (j|j)
          · change Vᴴ (τ i) (τ j)=Matrix.diagonal (star ∘ u) i j
            exact congrFun (congrFun hV' i) j
          · rfl
          · rfl
          · change (1:Matrix I I ℂ) (τ i) (τ j)=(1:Matrix J J ℂ) i j
            exact congrFun (congrFun (Matrix.submatrix_one_equiv τ (α:=ℂ)) i) j
        rw [hBlocks,← Matrix.diagonal_one,Matrix.fromBlocks_diagonal]
      rw [hLeft,hRight]
      rfl
    rw [← hEq]
    unfold D crossoverRankOneRegularSiteEdge
    rw [crossoverRankOneLocalGauged_eq_ring b y m hy]
    have hE₁ : E₁=crossoverRankOneSiteEdgeEquiv l := by
      ext (i|i)
      · change Sum.inl (τ i)=Sum.inl (i,(0,0))
        rw [hτ]
      · change Sum.inr (τ i)=Sum.inr (i,(0,0))
        rw [hτ]
    rw [hE₁]
  have hGaugeDet : L.det*R₀.det=1 := by
    rw [Matrix.det_diagonal,Matrix.det_diagonal,Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,mul_one,Function.comp_apply]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,norm_crossoverRankOneAngularScalar]
    norm_num
  have hPoly := crossoverBorderedSourcePolynomial_gauge L R₀ (T₀.submatrix E E)
    (B.submatrix E E) P₀ P₀ᴴ
  rw [hBase,hSource,hL,hU,hGaugeDet,Polynomial.C_1,one_mul] at hPoly
  have hPoly₀ := crossoverBorderedSourcePolynomial_submatrix T₀ B C Cᴴ E F
  rw [← Matrix.conjTranspose_submatrix,hNormal] at hPoly₀
  change crossoverRankOneCanonicalSourcePolynomial b y D (crossoverRankOneGaugedCutStaircase x y (z-a))=_
    at hPoly
  rw [hMode,← hPoly₀,← hPoly]

end NHBandPoisson
