module

public import NHBandPoisson.SchurFlagBlockFrameRotation
public import NHBandPoisson.GinibreSpecialDeterminantBounds
public import NHBandPoisson.GinibreNormalCompressionCore
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A zero-corner bordered determinant estimate for contractions, including singular blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem norm_det_le_pow_of_gram_deficit_posSemidef (A : Matrix I I ℂ)
    {a : ℝ} (ha : 0 ≤ a) (h : (a^2 • (1 : Matrix I I ℂ)-Aᴴ*A).PosSemidef) :
    ‖A.det‖ ≤ a^(Fintype.card I) := by
  by_cases hCard : 0 < Fintype.card I
  · have hTr := (Complex.nonneg_iff.mp h.trace_nonneg).1
    rw [Matrix.trace_sub,Complex.sub_re,Matrix.trace_smul,Complex.smul_re,
      Matrix.trace_one,Complex.natCast_re,sub_nonneg] at hTr
    change (Aᴴ*A).trace.re ≤ a^2*(Fintype.card I:ℝ) at hTr
    have hCard' : 0 < (Fintype.card I:ℝ) := by exact_mod_cast hCard
    have hMean : (Aᴴ*A).trace.re/(Fintype.card I:ℝ) ≤ a^2 :=
      (div_le_iff₀ hCard').mpr hTr
    have hPow := (norm_det_sq_le_meanGramTrace_pow A hCard).trans
      (pow_le_pow_left₀ (by
        exact div_nonneg (Complex.nonneg_iff.mp
          (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1 hCard'.le) hMean _)
    rw [← pow_mul,Nat.mul_comm 2, pow_mul] at hPow
    have ht : 0 ≤ a^(Fintype.card I) := pow_nonneg ha _
    nlinarith [norm_nonneg A.det]
  · have he : Fintype.card I=0 := by omega
    let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp he
    simp [Matrix.det_isEmpty]

omit [DecidableEq J] in
private theorem exists_kernel_of_not_posDef_gram (Q : Matrix J I ℂ)
    (hQ : ¬ (Qᴴ*Q).PosDef) :
    ∃ v : I → ℂ, v≠0 ∧ Q*ᵥv=0 := by
  have hUnit : ¬ IsUnit (Qᴴ*Q) := fun h ↦ hQ
    ((Matrix.posSemidef_conjTranspose_mul_self Q).posDef_iff_isUnit.mpr h)
  have hDet : (Qᴴ*Q).det=0 := by
    by_contra hn
    exact hUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  refine ⟨v,hv,dotProduct_star_self_eq_zero.mp ?_⟩
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hh,dotProduct_zero]

private theorem det_border_zero_of_right_gram_singular (P : Matrix I J ℂ)
    (Q : Matrix J I ℂ) (A : Matrix J J ℂ) (h : ¬ (Qᴴ*Q).PosDef) :
    (Matrix.fromBlocks (0 : Matrix I I ℂ) P Q A).det=0 := by
  obtain ⟨v,hv,hQ⟩ := exists_kernel_of_not_posDef_gram Q h
  let w : I ⊕ J → ℂ := Sum.elim v 0
  have hw : w≠0 := fun h₀ ↦ hv (funext fun i ↦ congrFun h₀ (Sum.inl i))
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,hw,?_⟩
  ext (i|j)
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,w]
  · simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,w] using congrFun hQ j

private theorem det_border_zero_of_left_gram_singular (P : Matrix I J ℂ)
    (Q : Matrix J I ℂ) (A : Matrix J J ℂ) (h : ¬ (P*Pᴴ).PosDef) :
    (Matrix.fromBlocks (0 : Matrix I I ℂ) P Q A).det=0 := by
  have h' : ¬ ((Pᴴ)ᴴ*Pᴴ).PosDef := by simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hz := det_border_zero_of_right_gram_singular Qᴴ Pᴴ Aᴴ h'
  rw [← Matrix.conjTranspose_zero,← Matrix.fromBlocks_conjTranspose,Matrix.det_conjTranspose] at hz
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hz

/-- A contractive matrix stays contractive under a compression by an isometry. -/
theorem one_sub_gram_compression_posSemidef (A : Matrix J J ℂ) (V : Matrix J I ℂ)
    (hA : ((1 : Matrix J J ℂ)-Aᴴ*A).PosSemidef) (hV : Vᴴ*V=1) :
    let C := Vᴴ*A*V
    ((1 : Matrix I I ℂ)-Cᴴ*C).PosSemidef := by
  intro C
  have hP : (1-V*Vᴴ : Matrix J J ℂ).PosSemidef := by
    let L := 1-V*Vᴴ
    have h := Matrix.posSemidef_conjTranspose_mul_self L
    unfold L at h
    have h' : (V*Vᴴ)*(V*Vᴴ)=V*Vᴴ := by
      rw [Matrix.mul_assoc V Vᴴ,← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
    simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      h',sub_self,sub_zero] using h
  have h := (hA.conjTranspose_mul_mul_same V).add
    (hP.conjTranspose_mul_mul_same (A*V))
  have hEq : Vᴴ*(1-Aᴴ*A)*V + (A*V)ᴴ*(1-V*Vᴴ)*(A*V) = 1-Cᴴ*C := by
    simp only [C,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ Aᴴ,← Matrix.mul_assoc Vᴴ Aᴴ,hV]
    abel
  exact hEq ▸ h

omit [Fintype I] [DecidableEq I] in
theorem mul_flagActiveRows_adjoint (e : I ↪ J) {K : Type*} (A : Matrix K J ℂ) :
    A*(flagActiveRows e)ᴴ = A.submatrix id e := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_submatrix] using congrArg Matrix.conjTranspose (flagActiveRows_mul e Aᴴ)

omit [Fintype I] in
theorem flagActiveRows_mul_adjoint (e : I ↪ J) : flagActiveRows e*(flagActiveRows e)ᴴ=1 := by
  rw [mul_flagActiveRows_adjoint]
  ext i j
  simp only [Matrix.submatrix_apply,id_eq,flagActiveRows_apply,e.injective.eq_iff,Matrix.one_apply]

omit [Fintype J] in
private theorem adjoint_flagActiveRows_mul_at (e : I ↪ J) (T : Matrix I I ℂ) (i j : I) :
    ((flagActiveRows e)ᴴ*T) (e i) j = T i j := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,flagActiveRows_apply,e.injective.eq_iff,
    apply_ite,star_one,star_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype J] [DecidableEq I] in
private theorem adjoint_flagActiveRows_mul_off (e : I ↪ J) (T : Matrix I I ℂ)
    {r : J} (hr : ∀ i, e i ≠ r) (j : I) : ((flagActiveRows e)ᴴ*T) r j = 0 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,flagActiveRows_apply,ite_eq_right (hr _),
    star_zero,zero_mul,Finset.sum_const_zero]

section FiniteBorder

variable {p t : ℕ}
local notation "F" => Fin p
local notation "G" => Fin t
local notation "K" => Fin (p+t)

private theorem fin_border_disjoint (i : F) (j : G) : Fin.castAdd t i ≠ Fin.natAdd p j := by
  intro h
  have e := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at e
  omega

private theorem norm_det_border_aligned (B C : Matrix F F ℂ) (A : Matrix K K ℂ) :
    let e := Fin.castAddEmb t
    let f := Fin.natAddEmb p
    ‖(Matrix.fromBlocks (0 : Matrix F F ℂ) (Bᴴ*flagActiveRows e)
      ((flagActiveRows e)ᴴ*C) A).det‖ =
      ‖B.det‖*‖C.det‖*‖(A.submatrix f f).det‖ := by
  intro e f
  let er : F ⊕ (F ⊕ G) ≃ F ⊕ K := (Equiv.refl F).sumCongr finSumFinEquiv
  let σ : Equiv.Perm (F ⊕ (F ⊕ G)) :=
    (Equiv.sumAssoc F F G).symm.trans (((Equiv.sumComm F F).sumCongr (Equiv.refl G)).trans
      (Equiv.sumAssoc F F G))
  let ec := σ.trans er
  let D := Matrix.fromBlocks (0 : Matrix F F ℂ) (Bᴴ*flagActiveRows e) ((flagActiveRows e)ᴴ*C) A
  have h : D.submatrix er ec =
      Matrix.fromBlocks Bᴴ 0
        (Matrix.fromRows (A.submatrix e e) (A.submatrix f e))
        (Matrix.fromBlocks C (A.submatrix e f) 0 (A.submatrix f f)) := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    · change (Bᴴ*flagActiveRows e) i (e j) = Bᴴ i j
      have he := congrArg star (adjoint_flagActiveRows_mul_at e B j i)
      rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        ← Matrix.conjTranspose_apply] at he
      exact he
    · change (Bᴴ*flagActiveRows e) i (f j) = 0
      have he := congrArg star (adjoint_flagActiveRows_mul_off e B
        (r:=f j) (fun a ↦ fin_border_disjoint (t:=t) a j) i)
      rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        star_zero] at he
      exact he
    · exact adjoint_flagActiveRows_mul_at e C i j
    · exact adjoint_flagActiveRows_mul_off e C (r:=f i) (fun a ↦ fin_border_disjoint (t:=t) a i) j
  rw [show ‖D.det‖ = ‖(D.submatrix er ec).det‖ from (norm_det_complex_submatrix_equiv D er ec).symm,
    h,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁,Matrix.det_conjTranspose,
    norm_mul,norm_mul,norm_star,mul_assoc]

set_option maxHeartbeats 2400000 in
/-- Bound a zero-corner bordered determinant by the two off-diagonal contraction scales. -/
theorem norm_det_border_zero_le (P : Matrix F K ℂ) (Q : Matrix K F ℂ) (A : Matrix K K ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : (a^2 • (1 : Matrix F F ℂ)-P*Pᴴ).PosSemidef)
    (hQ : (b^2 • (1 : Matrix F F ℂ)-Qᴴ*Q).PosSemidef)
    (hA : ((1 : Matrix K K ℂ)-Aᴴ*A).PosSemidef) :
    ‖(Matrix.fromBlocks (0 : Matrix F F ℂ) P Q A).det‖ ≤ a^p*b^p := by
  by_cases hQ₀ : (Qᴴ*Q).PosDef
  swap
  · rw [det_border_zero_of_right_gram_singular P Q A hQ₀,norm_zero]
    positivity
  by_cases hP₀ : (P*Pᴴ).PosDef
  swap
  · rw [det_border_zero_of_left_gram_singular P Q A hP₀,norm_zero]
    positivity
  let e : F ↪ K := Fin.castAddEmb t
  let f : G ↪ K := Fin.natAddEmb p
  obtain ⟨U,C,hC,hCC,hU⟩ := exists_schurFlagBlockRotation e Q hQ₀
  obtain ⟨V,B,hB,hBB,hV⟩ := exists_schurFlagBlockRotation e Pᴴ (by simpa using hP₀)
  have hP' : P*V.valᴴ = Bᴴ*flagActiveRows e := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hV
  let D := Matrix.fromBlocks (0 : Matrix F F ℂ) P Q A
  let A' := U.val*A*V.valᴴ
  have hRot : Matrix.fromBlocks (1 : Matrix F F ℂ) 0 0 U.val * D *
      Matrix.fromBlocks (1 : Matrix F F ℂ) 0 0 V.valᴴ =
      Matrix.fromBlocks 0 (Bᴴ*flagActiveRows e) ((flagActiveRows e)ᴴ*C) A' := by
    simp only [D,A',Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,
      Matrix.mul_zero,zero_add,add_zero,hP',hU]
  have hNorm := congrArg (fun X : Matrix (F ⊕ K) (F ⊕ K) ℂ ↦ ‖X.det‖) hRot
  simp only [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_conjTranspose,norm_mul,norm_star,norm_det_complexUnitary_eq_one,mul_one] at hNorm
  have hA' : ((1 : Matrix K K ℂ)-A'ᴴ*A').PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same V.valᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      complexUnitary_mul_conjTranspose V] at h
    have hGram : A'ᴴ*A' = V.val*(Aᴴ*A)*V.valᴴ := by
      simp only [A',Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ U.val,complexUnitary_conjTranspose_mul U,Matrix.one_mul]
    rwa [hGram]
  have hF : ((1 : Matrix G G ℂ)-(A'.submatrix f f)ᴴ*(A'.submatrix f f)).PosSemidef := by
    have h := one_sub_gram_compression_posSemidef A' (flagActiveRows f)ᴴ hA'
      (by rw [Matrix.conjTranspose_conjTranspose,flagActiveRows_mul_adjoint])
    dsimp only at h
    rw [Matrix.conjTranspose_conjTranspose,flagActiveRows_mul,mul_flagActiveRows_adjoint] at h
    exact h
  have h₁ : ‖B.det‖ ≤ a^p := by
    apply (norm_det_le_pow_of_gram_deficit_posSemidef B ha ?_).trans_eq (by rw [Fintype.card_fin])
    rw [hB.isHermitian.eq,hBB,Matrix.conjTranspose_conjTranspose]
    exact hP
  have h₂ : ‖C.det‖ ≤ b^p := by
    apply (norm_det_le_pow_of_gram_deficit_posSemidef C hb ?_).trans_eq (by rw [Fintype.card_fin])
    rw [hC.isHermitian.eq,hCC]
    exact hQ
  have h₃ : ‖(A'.submatrix f f).det‖ ≤ 1 := by
    simpa only [one_pow,one_smul] using
      norm_det_le_pow_of_gram_deficit_posSemidef (A'.submatrix f f) zero_le_one (by simpa using hF)
  calc
    _ = ‖B.det‖*‖C.det‖*‖(A'.submatrix f f).det‖ :=
      hNorm.trans (norm_det_border_aligned B C A')
    _ ≤ ‖B.det‖*‖C.det‖ := mul_le_of_le_one_right (by positivity) h₃
    _ ≤ _ := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

end FiniteBorder

/-- Indexed form of the bordered bound, used for principal submatrices. -/
theorem norm_det_border_le_of_card_le (P : Matrix I J ℂ) (Q : Matrix J I ℂ) (A : Matrix J J ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hSize : Fintype.card I ≤ Fintype.card J)
    (hP : (a^2 • (1 : Matrix I I ℂ)-P*Pᴴ).PosSemidef)
    (hQ : (b^2 • (1 : Matrix I I ℂ)-Qᴴ*Q).PosSemidef)
    (hA : ((1 : Matrix J J ℂ)-Aᴴ*A).PosSemidef) :
    ‖(Matrix.fromBlocks (0 : Matrix I I ℂ) P Q A).det‖ ≤ (a*b)^(Fintype.card I) := by
  let p := Fintype.card I
  let t := Fintype.card J-p
  let e : Fin p ≃ I := (Fintype.equivFin I).symm
  let f : Fin (p+t) ≃ J := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact Nat.add_sub_of_le hSize)
  let P' := P.submatrix e f
  let Q' := Q.submatrix f e
  let A' := A.submatrix f f
  have hP' : (a^2 • (1 : Matrix (Fin p) (Fin p) ℂ)-P'*P'ᴴ).PosSemidef := by
    have h := hP.submatrix e
    change (a^2 • ((1 : Matrix I I ℂ).submatrix e e)-(P*Pᴴ).submatrix e e).PosSemidef at h
    rw [Matrix.submatrix_one_equiv] at h
    simpa only [P',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv] using h
  have hQ' : (b^2 • (1 : Matrix (Fin p) (Fin p) ℂ)-Q'ᴴ*Q').PosSemidef := by
    have h := hQ.submatrix e
    change (b^2 • ((1 : Matrix I I ℂ).submatrix e e)-(Qᴴ*Q).submatrix e e).PosSemidef at h
    rw [Matrix.submatrix_one_equiv] at h
    simpa only [Q',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv] using h
  have hA' : ((1 : Matrix (Fin (p+t)) (Fin (p+t)) ℂ)-A'ᴴ*A').PosSemidef := by
    have h := hA.submatrix f
    change (((1 : Matrix J J ℂ).submatrix f f)-(Aᴴ*A).submatrix f f).PosSemidef at h
    rw [Matrix.submatrix_one_equiv] at h
    simpa only [A',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv] using h
  let H := Matrix.fromBlocks (0 : Matrix I I ℂ) P Q A
  let ef := e.sumCongr f
  have hH : H.submatrix ef ef = Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) P' Q' A' := by
    ext (i|i) (j|j) <;> rfl
  rw [← norm_det_complex_submatrix_equiv H ef ef,hH,mul_pow]
  exact norm_det_border_zero_le P' Q' A' ha hb hP' hQ' hA'

end NHBandPoisson
