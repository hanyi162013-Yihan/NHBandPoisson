module

public import NHBandPoisson.CrossoverArcAdaptedMixedFactorization
public import NHBandPoisson.CrossoverArcSpatialRegressionMean
public import NHBandPoisson.SchurFlagRingOrdinaryFactors
public import NHBandPoisson.GinibreCanonicalSchurFrame

/-! A common physical block rotation puts the input line and the
spatially weighted output line into the same amplitude subspace. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "I" => J × Fin 1
local notation "O" => J × Fin k
local notation "P" => Fin l
local notation "K" => Fin 1
local notation "U" => ComplexUnitary R
local notation "diagBlocks" => fun A B ↦ Matrix.fromBlocks A 0 0 B

private theorem spatialRingBlockDiagonal_reindex
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1)) (f : J→ℂ) :
    (Matrix.diagonal (fun r : R ↦ f (d r).1)).submatrix
      (ginibreRingAmplitudeLayout d) (ginibreRingAmplitudeLayout d)=
      diagBlocks (Matrix.diagonal (fun i : I ↦ f i.1))
        (Matrix.diagonal (fun i : O ↦ f i.1)) := by
  rw [Matrix.submatrix_diagonal_equiv]
  ext (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) <;>
    simp only [Matrix.diagonal_apply,Function.comp_apply,ginibreRingAmplitudeLayout_inl,
      ginibreRingAmplitudeLayout_inr,d.apply_symm_apply,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]

private theorem spatialRingNormalizedProjection_diagonal
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1)) (i : J) :
    schurFlagRingNormalizedProjection d i=Matrix.diagonal (fun r : R ↦ ginibreRingOrdinaryWeight i (d r).1) := by
  rw [schurFlagRingNormalizedProjection,schurFlagRingActiveProjection_diagonal,← Matrix.diagonal_smul]
  congr 1
  funext r
  by_cases hr : Adjacent i (d r).1 <;> simp [ginibreRingOrdinaryWeight,hr]

private theorem spatialRingAdaptedFrame_gram
    (T u : U) (e : I⊕O≃R) (f : P⊕O≃Fin m) :
    let X := (T.val*schurFlagUnitaryColumns u).submatrix e id
    let F := (T.val*schurFlagComplementColumns u).submatrix e f
    (Matrix.fromCols X F)ᴴ*Matrix.fromCols X F=1 := by
  intro X F
  let W := T.val*u.val
  let g := (Equiv.refl K).sumCongr f
  have hW : Matrix.fromCols X F=W.submatrix e g := by
    ext r (a|a)
    · change (T.val*schurFlagUnitaryColumns u) (e r) a=_
      rfl
    · change (T.val*schurFlagComplementColumns u) (e r) (f a)=_
      rfl
  rw [hW,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have h : Wᴴ*W=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc u.valᴴ T.valᴴ,← Matrix.mul_assoc T.valᴴ,
      complexUnitary_conjTranspose_mul T,Matrix.one_mul,complexUnitary_conjTranspose_mul u]
  rw [h,Matrix.submatrix_one_equiv]

set_option maxHeartbeats 5800000 in
theorem exists_det_ginibreSpatialRingDuality_eq_factors
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1)) (u v : U) (h : J→ℂ) {r : ℂ} (hr : r≠0)
    (hv : r • schurFlagUnitaryColumns v=Matrix.diagonal (fun i : R ↦ h (d i).1)*schurFlagUnitaryColumns u)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
    ∃ Q Q₀ : Matrix I K ℂ, ∃ L H : Matrix I P ℂ, ∃ B : J→Matrix K K ℂ,
      r • Q₀=Matrix.diagonal (fun i : I ↦ h i.1)*Q ∧
      (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1 ∧
      (Matrix.fromCols Q H)ᴴ*Matrix.fromCols Q H=1 ∧
      (∀ i,(B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b,Q (i,a) b=B i a b) ∧
      ∀ (a z : J→ℂ) (ξ : J × (K × K)→ℂ),
      let E (i : J) := schurFlagBlockProjection (fun i : R ↦ (d i).1) i
      let Λ := schurFlagRingNormalizedProjection d
      let C := schurFlagUnitaryColumns u
      let V := schurFlagComplementColumns v
      let U₀ := schurFlagComplementColumns u
      let A (i : J) := crossoverRankOneScalarMatrix (a i)
      let Z := Matrix.diagonal (fun i : R ↦ z (d i).1)
      let Z' := Matrix.diagonal (fun i : I ↦ z i.1)
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean E Λ C V U₀ A Z)
        (fun _ : K ↦ 0) (fun i ↦ Vᴴ*E i*V)
        (fun i ↦ flagComplementCovariance (Λ i) C U₀) ξ).det=
      (ginibreDualityFlavorCovarianceMatrix (ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock
        ginibreRingAmplitudeActive Q L H A Z') (fun _ : K ↦ 0)
        (fun i ↦ Lᴴ*ginibreRingAmplitudeBlock i*L)
        (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q H) ξ).det*
        ∏ i : J,(ginibreOrdinaryCoordinateMatrix (fun _ : K ↦ z i)
          (fun j ↦ ginibreRingOrdinaryWeight j i) i ξ).det^k := by
  let C := schurFlagUnitaryColumns u
  let C₀ := schurFlagUnitaryColumns v
  obtain ⟨T,B,hB,hT,hBlock⟩ := exists_schurFlagRingCanonicalRotation d (Fin.castAddEmb k) C hMass
  let e := ginibreRingAmplitudeLayout d
  have hc : Fintype.card (P⊕O)=Fintype.card (Fin m) := by
    have he := Fintype.card_congr d
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site,Nat.mul_add,Nat.succ_mul] at he ⊢
    omega
  let f := Fintype.equivOfCardEq hc
  let Q := (T.val*C).submatrix (e ∘ Sum.inl) id
  let Q₀ := (T.val*C₀).submatrix (e ∘ Sum.inl) id
  let L₀ := (T.val*schurFlagComplementColumns v).submatrix e f
  let H₀ := (T.val*schurFlagComplementColumns u).submatrix e f
  have hQ : (T.val*C).submatrix e id=Matrix.fromRows Q (0:Matrix O K ℂ) := by
    ext (⟨i,j⟩|⟨i,j⟩) b
    · rfl
    · rw [Matrix.submatrix_apply,ginibreRingAmplitudeLayout_inr,Matrix.fromRows_apply_inr,Matrix.zero_apply]
      have hh := congrFun (congrFun (hT i) (Fin.natAdd 1 j)) b
      change (T.val*C) (d.symm (i,Fin.natAdd 1 j)) b=_ at hh ⊢
      rw [hh,Matrix.mul_apply,Fin.sum_univ_one]
      have hn : (Fin.castAddEmb k : Fin 1↪Fin (1+k)) 0≠Fin.natAdd 1 j := by
        intro he
        have hh := congrArg Fin.val he
        change (0:ℕ)=1+j.val at hh
        omega
      simp only [Matrix.conjTranspose_apply,flagActiveRows_apply,ite_eq_right hn,star_zero,zero_mul]
  let D := Matrix.diagonal (fun i : R ↦ h (d i).1)
  have hD : T.val*D=D*T.val := by
    have hd := hBlock h
    change T.val*D*T.valᴴ=D at hd
    have hh := congrArg (fun A : Matrix R R ℂ ↦ A*T.val) hd
    simpa only [Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.mul_one] using hh
  have hV : r • (T.val*C₀)=D*(T.val*C) := by
    rw [← Matrix.mul_smul,hv,← Matrix.mul_assoc,hD,Matrix.mul_assoc]
  have hWeighted : r • Q₀=Matrix.diagonal (fun i : I ↦ h i.1)*Q := by
    ext i j
    rw [Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul]
    have hh := congrFun (congrFun hV (e (Sum.inl i))) j
    change (r • (T.val*C₀)) (e (Sum.inl i)) j=(D*(T.val*C)) (e (Sum.inl i)) j at hh
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul] at hh
    have he : (d (e (Sum.inl i))).1=i.1 := by
      rcases i with ⟨i,a⟩
      simp only [e,ginibreRingAmplitudeLayout_inl,d.apply_symm_apply]
    simpa only [Q₀,Q,Matrix.submatrix_apply,Function.comp_apply,id_eq,D,he] using hh
  have hQ₀ : (T.val*C₀).submatrix e id=Matrix.fromRows Q₀ (0:Matrix O K ℂ) := by
    ext (⟨i,j⟩|⟨i,j⟩) b
    · rfl
    · have hv' := congrFun (congrFun hV (e (Sum.inr (i,j)))) b
      have hz := congrFun (congrFun hQ (Sum.inr (i,j))) b
      change (T.val*C) (e (Sum.inr (i,j))) b=0 at hz
      rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,hz,mul_zero] at hv'
      exact (mul_eq_zero.mp hv').resolve_left hr
  have hGramH := spatialRingAdaptedFrame_gram T u e f
  have hGramL := spatialRingAdaptedFrame_gram T v e f
  dsimp only at hGramH hGramL
  rw [hQ] at hGramH
  rw [hQ₀] at hGramL
  let e₀ : K⊕P≃I := ((Equiv.refl K).sumCongr (finCongr (Nat.one_mul l).symm)).trans
    (ginibreRingFramePivotLayout l 1).symm
  let e₁ := e.trans (((Equiv.refl K).sumCongr f).symm)
  obtain ⟨L,H,hL,hH,hFactor⟩ :=
    exists_det_ginibreSpatialProjectedFlagDual_adapted (S:=J) e₀ e₁ Q Q₀ L₀ H₀ hGramL hGramH
  have hQB (i : J) (a b : K) : Q (i,a) b=B i a b := by
    change (T.val*C) (ginibreRingAmplitudeLayout d (.inl (i,a))) b=_
    rw [ginibreRingAmplitudeLayout_inl]
    have hh := congrFun (congrFun (hT i) (Fin.castAdd k a)) b
    change (T.val*C) (d.symm (i,Fin.castAdd k a)) b=_ at hh
    rw [hh,Matrix.mul_apply]
    let e' : K↪Fin (1+k) := Fin.castAddEmb k
    change (∑ j,star (flagActiveRows e' j (e' a))*B i j b)=_
    simp only [flagActiveRows_apply,e'.injective.eq_iff,apply_ite,star_one,star_zero,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨Q,Q₀,L,H,B,hWeighted,hL,hH,fun i ↦ ⟨(hB i).1,(hB i).2,hQB i⟩,?_⟩
  intro a z ξ E Λ C' V U₀ A Z Z'
  have hE (i : J) : T.val*E i*T.valᴴ=E i := hBlock (fun s ↦ if s=i then 1 else 0)
  have hΛ (i : J) : T.val*Λ i*T.valᴴ=Λ i := by
    simp only [Λ,spatialRingNormalizedProjection_diagonal]
    exact hBlock (ginibreRingOrdinaryWeight i)
  have hZ : T.val*Z*T.valᴴ=Z := hBlock z
  have hRot := ginibreSpatialProjectedFlagDual_ambientUnitary T E Λ C' V U₀ A Z (fun _ ↦ 0) ξ
  simp only [hE,hΛ,hZ] at hRot
  rw [← hRot]
  have hRe := congrArg Matrix.det
    (ginibreSpatialProjectedFlagDual_reindex e f E Λ (T.val*C') (T.val*V) (T.val*U₀) A Z (fun _ ↦ 0) ξ)
  rw [Matrix.det_submatrix_equiv_self] at hRe
  rw [← hRe]
  have hEb (i : J) : (E i).submatrix e e=
      diagBlocks (ginibreRingAmplitudeBlock i) (Matrix.diagonal (fun o : O ↦ if o.1=i then 1 else 0)) :=
    spatialRingBlockDiagonal_reindex d (fun s ↦ if s=i then 1 else 0)
  have hΛb (i : J) : (Λ i).submatrix e e=
      diagBlocks (ginibreRingAmplitudeActive i) (Matrix.diagonal (fun o : O ↦ ginibreRingOrdinaryWeight i o.1)) := by
    simp only [Λ,spatialRingNormalizedProjection_diagonal]
    exact spatialRingBlockDiagonal_reindex d (ginibreRingOrdinaryWeight i)
  have hZb : Z.submatrix e e=diagBlocks Z' (Matrix.diagonal (fun o : O ↦ z o.1)) :=
    spatialRingBlockDiagonal_reindex d z
  change (ginibreDualityFlavorCovarianceMatrix
    (ginibreSpatialProjectedFlagMean (fun i ↦ (E i).submatrix e e) (fun i ↦ (Λ i).submatrix e e)
      ((T.val*C).submatrix e id) L₀ H₀ A (Z.submatrix e e)) (fun _ : K ↦ 0)
    (fun i ↦ L₀ᴴ*(E i).submatrix e e*L₀)
    (fun i ↦ flagComplementCovariance ((Λ i).submatrix e e) ((T.val*C).submatrix e id) H₀) ξ).det=_
  simp only [hEb,hΛb,hZb,hQ]
  rw [hFactor ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Prod.fst
    (fun i o ↦ ginibreRingOrdinaryWeight i o.1) A Z' (fun o ↦ z o.1) ξ]
  congr 1
  simpa only [zero_sub,neg_neg] using
    (prod_ginibreOrdinaryCoordinateMatrix_spatialBlockPower (fun _ : K ↦ 0) (fun i ↦ -z i)
      ginibreRingOrdinaryWeight ξ (n:=k))

end NHBandPoisson
