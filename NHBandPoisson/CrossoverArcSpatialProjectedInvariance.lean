module

public import NHBandPoisson.CrossoverArcSpatialMeanBlocks
public import NHBandPoisson.CrossoverArcMixedComplementBasis
public import NHBandPoisson.GinibreComplementBasisInvariance
public import NHBandPoisson.GinibreProjectedFlagInvariance
public import NHBandPoisson.GinibreProjectedFlagReindex

/-! The spatial mixed mean and the two projected covariances transform
together under a physical block rotation and coordinate reindexing. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J P O S : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype O] [Fintype S]
  [DecidableEq I] [DecidableEq P] [DecidableEq O] {k : ℕ}
local notation "K" => Fin k

omit [Fintype J] [Fintype P] [Fintype O] [Fintype S] [DecidableEq P] [DecidableEq O] in
private theorem spatialProjectedAmbientCancel {A : Type*} (T : ComplexUnitary I) (X : Matrix I A ℂ) :
    T.valᴴ*(T.val*X)=X := by
  rw [← Matrix.mul_assoc,complexUnitary_conjTranspose_mul T,Matrix.one_mul]

omit [Fintype I] [Fintype J] [Fintype P] [Fintype O] [DecidableEq I] [DecidableEq P] [DecidableEq O] in
private theorem spatialSubmatrixSum
    {A B C D : Type*} (x : S→Matrix A B ℂ) (e₁ : C→A) (e₂ : D→B) :
    (∑ i : S,x i).submatrix e₁ e₂=∑ i : S,(x i).submatrix e₁ e₂ := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

omit [Fintype I] [Fintype J] [Fintype P] [Fintype O] [Fintype S]
    [DecidableEq I] [DecidableEq P] [DecidableEq O] in
private theorem spatialSubmatrixIdMiddle
    {A B C D E : Type*} [Fintype B]
    (X : Matrix A B ℂ) (Y : Matrix B C ℂ) (p : D→A) (q : E→C) :
    X.submatrix p id * Y.submatrix id q=(X*Y).submatrix p q :=
  Matrix.submatrix_mul_equiv X Y p (Equiv.refl B) q

omit [Fintype J] [Fintype P] [Fintype O] [DecidableEq P] [DecidableEq O] in
theorem ginibreSpatialProjectedFlagMean_ambientUnitary
    (T : ComplexUnitary I) (E Λ : S→Matrix I I ℂ)
    (Q : Matrix I K ℂ) (L H : Matrix I P ℂ)
    (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) :
    ginibreSpatialProjectedFlagMean (fun i ↦ T.val*E i*T.valᴴ)
      (fun i ↦ T.val*Λ i*T.valᴴ) (T.val*Q) (T.val*L) (T.val*H) a (T.val*Z*T.valᴴ)=
      ginibreSpatialProjectedFlagMean E Λ Q L H a Z := by
  unfold ginibreSpatialProjectedFlagMean
  simp only [Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  · simp_rw [Matrix.mul_sum,Matrix.sum_mul,flagConstraintCovariance_ambientUnitary]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,spatialProjectedAmbientCancel]
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,spatialProjectedAmbientCancel]

omit [Fintype J] [Fintype O] [DecidableEq O] in
theorem ginibreSpatialProjectedFlagDual_ambientUnitary
    (T : ComplexUnitary I) (E Λ : S→Matrix I I ℂ)
    (Q : Matrix I K ℂ) (L H : Matrix I P ℂ)
    (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) (z : K→ℂ) (ξ : S × (K × K)→ℂ) :
    (ginibreDualityFlavorCovarianceMatrix
      (ginibreSpatialProjectedFlagMean (fun i ↦ T.val*E i*T.valᴴ) (fun i ↦ T.val*Λ i*T.valᴴ)
        (T.val*Q) (T.val*L) (T.val*H) a (T.val*Z*T.valᴴ)) z
      (fun i ↦ (T.val*L)ᴴ*(T.val*E i*T.valᴴ)*(T.val*L))
      (fun i ↦ flagComplementCovariance (T.val*Λ i*T.valᴴ) (T.val*Q) (T.val*H)) ξ)=
      ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L H a Z) z
        (fun i ↦ Lᴴ*E i*L) (fun i ↦ flagComplementCovariance (Λ i) Q H) ξ := by
  rw [ginibreSpatialProjectedFlagMean_ambientUnitary]
  simp_rw [flagComplementCovariance_ambientUnitary]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,spatialProjectedAmbientCancel]

omit [Fintype P] [Fintype O] [DecidableEq I] [DecidableEq P] [DecidableEq O] in
theorem ginibreSpatialProjectedFlagMean_reindex
    (e : J≃I) (f : O≃P) (E Λ : S→Matrix I I ℂ) (Q : Matrix I K ℂ)
    (L H : Matrix I P ℂ) (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) :
    ginibreSpatialProjectedFlagMean (fun i ↦ (E i).submatrix e e) (fun i ↦ (Λ i).submatrix e e)
      (Q.submatrix e id) (L.submatrix e f) (H.submatrix e f) a (Z.submatrix e e)=
      (ginibreSpatialProjectedFlagMean E Λ Q L H a Z).submatrix f f := by
  unfold ginibreSpatialProjectedFlagMean
  have hA (i : S) : (Q.submatrix e id)*a i=(Q*a i).submatrix e id := by
    simpa only [Equiv.coe_refl,Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv Q (a i) e (Equiv.refl K) id)
  have hB (i : S) : (flagConstraintCovariance (Λ i) Q)⁻¹*(Qᴴ.submatrix id e)=
      (((flagConstraintCovariance (Λ i) Q)⁻¹)*Qᴴ).submatrix id e := by
    simpa only [Equiv.coe_refl,Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv (flagConstraintCovariance (Λ i) Q)⁻¹ Qᴴ id (Equiv.refl K) e)
  have hSub (X Y : Matrix I I ℂ) : X.submatrix e e-Y.submatrix e e=(X-Y).submatrix e e := rfl
  have hTerm (i : S) : (E i).submatrix e e*(Q.submatrix e id*a i)*
      ((flagConstraintCovariance ((Λ i).submatrix e e) (Q.submatrix e id))⁻¹*
        (Q.submatrix e id)ᴴ*(Λ i).submatrix e e)=
      (E i*(Q*a i)*((flagConstraintCovariance (Λ i) Q)⁻¹*Qᴴ*Λ i)).submatrix e e := by
    simp only [flagConstraintCovariance_reindex,Matrix.conjTranspose_submatrix,hA,hB,
      Matrix.submatrix_mul_equiv,spatialSubmatrixIdMiddle]
  simp only [hTerm,← spatialSubmatrixSum,hSub]
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

omit [DecidableEq I] in
theorem ginibreSpatialProjectedFlagDual_reindex
    (e : J≃I) (f : O≃P) (E Λ : S→Matrix I I ℂ) (Q : Matrix I K ℂ)
    (L H : Matrix I P ℂ) (a : S→Matrix K K ℂ) (Z : Matrix I I ℂ) (z : K→ℂ) (ξ : S × (K × K)→ℂ) :
    ginibreDualityFlavorCovarianceMatrix
      (ginibreSpatialProjectedFlagMean (fun i ↦ (E i).submatrix e e) (fun i ↦ (Λ i).submatrix e e)
        (Q.submatrix e id) (L.submatrix e f) (H.submatrix e f) a (Z.submatrix e e)) z
      (fun i ↦ (L.submatrix e f)ᴴ*(E i).submatrix e e*(L.submatrix e f))
      (fun i ↦ flagComplementCovariance ((Λ i).submatrix e e) (Q.submatrix e id) (H.submatrix e f)) ξ=
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L H a Z) z
        (fun i ↦ Lᴴ*E i*L) (fun i ↦ flagComplementCovariance (Λ i) Q H) ξ).submatrix
        (ginibreFlavorIndexEquiv f k) (ginibreFlavorIndexEquiv f k) := by
  simp only [ginibreSpatialProjectedFlagMean_reindex,flagComplementCovariance_reindex,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,ginibreDualityFlavorCovarianceMatrix_reindex]

omit [Fintype J] [Fintype O] [DecidableEq O] in
theorem det_ginibreSpatialProjectedFlagDual_changeComplements
    (e : I≃Fin 1⊕P) (E Λ : S→Matrix I I ℂ)
    (Q Q₀ : Matrix I (Fin 1) ℂ) (L L' H H' : Matrix I P ℂ)
    (hL : (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1)
    (hL' : (Matrix.fromCols Q₀ L')ᴴ*Matrix.fromCols Q₀ L'=1)
    (hH : (Matrix.fromCols Q H)ᴴ*Matrix.fromCols Q H=1)
    (hH' : (Matrix.fromCols Q H')ᴴ*Matrix.fromCols Q H'=1)
    (a : S→Matrix (Fin 1) (Fin 1) ℂ) (Z : Matrix I I ℂ) (ξ : S × (Fin 1 × Fin 1)→ℂ) :
    (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L' H' a Z)
      (fun _ : Fin 1 ↦ 0) (fun i ↦ (L')ᴴ*E i*L')
      (fun i ↦ flagComplementCovariance (Λ i) Q H') ξ).det=
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ Q L H a Z)
        (fun _ : Fin 1 ↦ 0) (fun i ↦ Lᴴ*E i*L)
        (fun i ↦ flagComplementCovariance (Λ i) Q H) ξ).det := by
  obtain ⟨U,hU⟩ := exists_unitary_change_schurFlagComplement e Q₀ L L' hL hL'
  obtain ⟨V,hV⟩ := exists_unitary_change_schurFlagComplement e Q H H' hH hH'
  have hD : ginibreSpatialProjectedFlagMean E Λ Q L' H' a Z=
      U.valᴴ*ginibreSpatialProjectedFlagMean E Λ Q L H a Z*V.val := by
    simp only [← hU,← hV,ginibreSpatialProjectedFlagMean,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hE (i : S) : (L')ᴴ*E i*L'=U.valᴴ*(Lᴴ*E i*L)*U.val := by
    simp only [← hU,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hB (i : S) : flagComplementCovariance (Λ i) Q H'=
      V.valᴴ*flagComplementCovariance (Λ i) Q H*V.val := by
    simp only [← hV,flagComplementCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hD,hE,hB,det_ginibreDualityFlavorCovarianceMatrix_rankOne_changeMixedBasis]

end NHBandPoisson
