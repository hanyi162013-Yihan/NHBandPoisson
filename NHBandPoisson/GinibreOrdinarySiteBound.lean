module

public import NHBandPoisson.GinibreBorderedDeterminantBound
public import NHBandPoisson.GinibreDiagonalDeterminantExpansion
public import NHBandPoisson.GinibreRingAngularLower
public import NHBandPoisson.GinibrePolarDeterminantPolynomial

/-! The sharp ordinary determinant bound keeps the angular loss in the full radial coefficient. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem norm_det_border_empty (P Q C : M) :
    ‖(Matrix.fromBlocks (0 : Matrix (↑(∅ : Finset F)) (↑(∅ : Finset F)) ℂ)
      (P.submatrix Subtype.val id) (Q.submatrix id Subtype.val) C).det‖ = ‖C.det‖ := by
  let _ : IsEmpty (↑(∅ : Finset F)) := ⟨fun i ↦ Finset.notMem_empty i.val i.property⟩
  have h : Q.submatrix id (Subtype.val : ↑(∅ : Finset F) → F) = 0 := by
    ext i j
    exact isEmptyElim j
  rw [h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_isEmpty,one_mul]

private theorem norm_det_border_restricted_le (P Q C : M) (s : Finset F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : (a^2 • (1:M)-P*Pᴴ).PosSemidef)
    (hQ : (b^2 • (1:M)-Qᴴ*Q).PosSemidef)
    (hC : ((1:M)-Cᴴ*C).PosSemidef) :
    ‖(Matrix.fromBlocks (0 : Matrix s s ℂ) (P.submatrix Subtype.val id)
      (Q.submatrix id Subtype.val) C).det‖ ≤ (a*b)^s.card := by
  let e : s ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  have hP' : (a^2 • (1 : Matrix s s ℂ)-
      (P.submatrix e id)*(P.submatrix e id)ᴴ).PosSemidef := by
    have h := hP.submatrix e
    change (a^2 • (1:M).submatrix e e-(P*Pᴴ).submatrix e e).PosSemidef at h
    rw [Matrix.submatrix_one_embedding] at h
    rw [Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul_equiv P Pᴴ e (Equiv.refl F) e) ▸ h
  have hQ' : (b^2 • (1 : Matrix s s ℂ)-
      (Q.submatrix id e)ᴴ*(Q.submatrix id e)).PosSemidef := by
    have h := hQ.submatrix e
    change (b^2 • (1:M).submatrix e e-(Qᴴ*Q).submatrix e e).PosSemidef at h
    rw [Matrix.submatrix_one_embedding] at h
    rw [Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul_equiv Qᴴ Q e (Equiv.refl F) e) ▸ h
  have hSize : Fintype.card s ≤ Fintype.card F := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ s
  simpa only [Fintype.card_coe,e,Function.Embedding.coeFn_mk] using
    norm_det_border_le_of_card_le (P.submatrix e id) (Q.submatrix id e) C ha hb hSize hP' hQ' hC

set_option maxHeartbeats 2400000 in
theorem norm_det_bordered_radial_diagonal_le (r : F → ℝ) (hr : ∀ i, 0 ≤ r i)
    (P Q C : M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : (a^2 • (1:M)-P*Pᴴ).PosSemidef)
    (hQ : (b^2 • (1:M)-Qᴴ*Q).PosSemidef)
    (hC : ((1:M)-Cᴴ*C).PosSemidef) :
    ‖(Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (r i:ℂ))) P Q C).det‖ ≤
      (∏ i, (r i+a*b))-(1-‖C.det‖)*(∏ i, r i) := by
  rw [det_fromBlocks_diagonal_eq_sum_bordered]
  let radialProduct (s : Finset F) := ∏ i ∈ sᶜ, r i
  let A (s : Finset F) :=
    (Matrix.fromBlocks (0 : Matrix s s ℂ) (P.submatrix Subtype.val id)
      (Q.submatrix id Subtype.val) C).det
  let c (s : Finset F) := if s=∅ then ‖C.det‖ else (a*b)^s.card
  have hCoeff (s : Finset F) : ‖A s‖ ≤ c s := by
    by_cases hs : s=∅
    · subst s
      simp only [c,ite_true]
      exact (norm_det_border_empty P Q C).le
    · simp only [c,ite_eq_right hs]
      exact norm_det_border_restricted_le P Q C s ha hb hP hQ hC
  have hTerm (s : Finset F) :
      radialProduct s*c s = (a*b)^s.card*radialProduct s -
        (if s=∅ then (1-‖C.det‖)*(∏ i, r i) else 0) := by
    by_cases hs : s=∅
    · subst s
      simp only [radialProduct,c,Finset.card_empty,pow_zero,Finset.compl_empty,one_mul,ite_true]
      ring
    · simp [c,hs,mul_comm]
  calc
    _ ≤ ∑ s : Finset F, ‖(∏ i ∈ sᶜ, (r i:ℂ))*A s‖ := norm_sum_le _ _
    _ = ∑ s : Finset F, radialProduct s*‖A s‖ := by
      simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg (hr _),radialProduct]
    _ ≤ ∑ s : Finset F, radialProduct s*c s := Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hCoeff s) (Finset.prod_nonneg fun i _ ↦ hr i)
    _ = _ := by
      simp only [hTerm,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [show (∏ i, (r i+a*b)) = ∏ i : F, (a*b+r i) from
        Finset.prod_congr rfl fun i _ ↦ add_comm _ _,Fintype.prod_add]
      simp only [Finset.prod_const,radialProduct]

private theorem det_ginibreUnitary_conjugation (V : ComplexUnitary F) (A : M) :
    (V.val*A*V.valᴴ).det = A.det := by
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,
    complexUnitary_mul_conjTranspose V,Matrix.det_one,one_mul]

set_option maxHeartbeats 2500000 in
/-- The ordinary determinant estimate for an arbitrary positive radial matrix. -/
theorem norm_det_bordered_radial_le (R P Q C : M) (hR : R.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : (a^2 • (1:M)-P*Pᴴ).PosSemidef)
    (hQ : (b^2 • (1:M)-Qᴴ*Q).PosSemidef)
    (hC : ((1:M)-Cᴴ*C).PosSemidef) :
    ‖(Matrix.fromBlocks R P Q C).det‖ ≤
      (R+((a*b:ℝ):ℂ) • (1:M)).det.re-(1-‖C.det‖)*R.det.re := by
  let V : ComplexUnitary F := hR.isHermitian.eigenvectorUnitary
  let r := hR.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i ↦ (r i:ℂ))
  let P' := V.valᴴ*P
  let Q' := Q*V.val
  have hR' : R = V.val*D*V.valᴴ := hR.isHermitian.spectral_theorem
  have hRD : V.valᴴ*R*V.val=D := by
    rw [hR',← Matrix.mul_assoc V.valᴴ (V.val*D) V.valᴴ,← Matrix.mul_assoc V.valᴴ V.val D,
      complexUnitary_conjTranspose_mul V,Matrix.one_mul,Matrix.mul_assoc D V.valᴴ V.val,
      complexUnitary_conjTranspose_mul V,Matrix.mul_one]
  have hM : Matrix.fromBlocks V.valᴴ 0 0 (1:M) * Matrix.fromBlocks R P Q C *
      Matrix.fromBlocks V.val 0 0 (1:M) = Matrix.fromBlocks D P' Q' C := by
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,
      Matrix.mul_one,zero_add,add_zero,hRD,P',Q']
  have hN := congrArg (fun A : Matrix (F ⊕ F) (F ⊕ F) ℂ ↦ ‖A.det‖) hM
  simp only [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_conjTranspose,
    norm_mul,norm_star,norm_det_complexUnitary_eq_one,one_mul,mul_one] at hN
  have hP' : (a^2 • (1:M)-P'*P'ᴴ).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same V.val
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      complexUnitary_conjTranspose_mul V] at h
    simpa only [P',Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  have hQ' : (b^2 • (1:M)-Q'ᴴ*Q').PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same V.val
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      complexUnitary_conjTranspose_mul V] at h
    simpa only [Q',Matrix.conjTranspose_mul,Matrix.mul_assoc] using h
  have hD : R.det.re = ∏ i, r i := by
    rw [hR',det_ginibreUnitary_conjugation,Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  let X := Unitary.conjStarAlgAut ℂ M V
  have hShift : (R+((a*b:ℝ):ℂ) • (1:M)).det.re = ∏ i, (r i+a*b) := by
    have hE : Matrix.diagonal (fun i ↦ ((r i+a*b:ℝ):ℂ)) = D+((a*b:ℝ):ℂ) • (1:M) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [D,smul_eq_mul]
      · simp [D,hij]
    rw [hR']
    change (X D+((a*b:ℝ):ℂ) • (1:M)).det.re = _
    rw [← map_one X,← map_smul X,← map_add X,← hE,show ∀ A : M, (X A).det = A.det from
      det_ginibreUnitary_conjugation V,Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  rw [hN,hD,hShift]
  exact norm_det_bordered_radial_diagonal_le r (fun i ↦ hR.eigenvalues_nonneg i) P' Q' C ha hb hP' hQ' hC

private theorem ginibreRingAngularLower_contraction {l : ℕ} (hL : 3 ≤ l+1)
    (Y : Fin (l+1) → ComplexUnitary F) (i : Fin (l+1)) :
    ((1:M)-(ginibreRingAngularLower Y i)ᴴ*(ginibreRingAngularLower Y i)).PosSemidef := by
  let U₁ := (Y ((finRotate (l+1)).symm i))⁻¹
  let U₂ := (Y i)⁻¹
  let U₃ := (Y (finRotate (l+1) i))⁻¹
  have h : ginibreRingAngularLower Y i = ginibreUnitaryTripleAverage U₁ U₂ U₃ :=
    ginibreRingAngularLower_eq_neighbors hL Y i
  rw [h,ginibreUnitaryTripleAverage_gramDeficit]
  refine (((Matrix.posSemidef_conjTranspose_mul_self (U₁.val-U₂.val)).add
    (Matrix.posSemidef_conjTranspose_mul_self (U₁.val-U₃.val))).add
    (Matrix.posSemidef_conjTranspose_mul_self (U₂.val-U₃.val))).smul ?_
  exact Complex.nonneg_iff.mpr ⟨by norm_num,by norm_num⟩

private theorem ginibreDiagonalSpectral_gramDeficit (z : F → ℂ) {e : ℝ}
    (hz : ∀ a, ‖z a‖ ≤ e) :
    (e^2 • (1:M)-(Matrix.diagonal z)*(Matrix.diagonal z)ᴴ).PosSemidef := by
  let D := Matrix.diagonal z
  have h : (e^2 • (1:M)-D*Dᴴ) =
      Matrix.diagonal (fun a ↦ ((e^2-‖z a‖^2:ℝ):ℂ)) := by
    rw [show Dᴴ = Matrix.diagonal (fun a ↦ conj (z a)) by
      rw [Matrix.diagonal_conjTranspose]; rfl,show D = Matrix.diagonal z from rfl,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a=b
    · subst b
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
        Matrix.diagonal_apply_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub]
    · simp [hab]
  rw [h,Matrix.posSemidef_diagonal_iff]
  intro a
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hz a) _),
    (Complex.ofReal_im (e^2-‖z a‖^2)).symm⟩

set_option maxHeartbeats 2700000 in
/-- Lemma 11.14 for the ordinary factor in the actual redistributed ring integral.
The estimate allows a singular lower block and retains the exact scalar shift. -/
theorem norm_det_ginibreRingOrdinary_redistributed_le {l : ℕ} (hL : 3 ≤ l+1)
    (z : F → ℂ) (X : Fin (l+1) → M) (Y : Fin (l+1) → ComplexUnitary F) (i : Fin (l+1))
    (hX : (X i).PosSemidef) {e : ℝ} (he : 0 ≤ e) (hz : ∀ a, ‖z a‖ ≤ e) :
    ‖(ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
        (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det‖ ≤
      (X i+((e^2:ℝ):ℂ) • (1:M)).det.re -
        (1-Real.exp (-ginibreRingAngularGap Y i/18))*(X i).det.re := by
  let Z := Matrix.diagonal z
  let Ψ := ginibreRingAngularLower Y i
  let U := (Y i).val
  let D := ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z
    (fun j ↦ ginibreRingOrdinaryWeight j i) i (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)
  have hD : D=Matrix.fromBlocks Z (-(X i*U)) Ψ Zᴴ := by
    ext (a|a) (b|b) <;>
      simp [D,ginibreFormalOrdinaryMatrix,Z,Ψ,U,ginibreRingAngularLower,Matrix.sum_apply,
        Matrix.smul_apply,Matrix.diagonal_conjTranspose]
    rfl
  have hSwap : D.submatrix id (Equiv.sumComm F F) = Matrix.fromBlocks (-(X i*U)) Z Zᴴ Ψ := by
    rw [hD]
    ext (a|a) (b|b) <;> rfl
  let B := Matrix.fromBlocks (-(X i*U)) Z Zᴴ Ψ
  have hNorm : ‖D.det‖=‖B.det‖ := by
    have h := norm_det_complex_submatrix_equiv D (Equiv.refl (F ⊕ F)) (Equiv.sumComm F F)
    change ‖(D.submatrix id (Equiv.sumComm F F)).det‖=‖D.det‖ at h
    rw [hSwap] at h
    exact h.symm
  let P := -(Zᴴ*Uᴴ)
  have hB : B*Matrix.fromBlocks (-Uᴴ) 0 0 (1:M) = Matrix.fromBlocks (X i) Z P Ψ := by
    simp only [B,P,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.mul_one,
      zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,
      show U*Uᴴ=1 from complexUnitary_mul_conjTranspose (Y i)]
  have hN := congrArg (fun A : Matrix (F ⊕ F) (F ⊕ F) ℂ ↦ ‖A.det‖) hB
  have hU : ‖U.det‖=1 := norm_det_complexUnitary_eq_one (Y i)
  simp only [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_neg,
    Matrix.det_conjTranspose,norm_mul,norm_pow,norm_neg,norm_one,norm_star,one_pow,hU,
    mul_one] at hN
  have hZ : (e^2 • (1:M)-Z*Zᴴ).PosSemidef := ginibreDiagonalSpectral_gramDeficit z hz
  have hP : (e^2 • (1:M)-Pᴴ*P).PosSemidef := by
    have h := hZ.conjTranspose_mul_mul_same Uᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,show U*Uᴴ=1 from complexUnitary_mul_conjTranspose (Y i)] at h
    simpa only [P,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  have hC := ginibreRingAngularLower_contraction hL Y i
  have hDet := norm_det_bordered_radial_le (X i) Z P Ψ hX he he hZ hP hC
  have hr : 0 ≤ (X i).det.re := (Complex.nonneg_iff.mp hX.det_nonneg).1
  rw [← pow_two] at hDet
  change ‖D.det‖ ≤ _
  rw [hNorm,hN]
  refine hDet.trans ?_
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (norm_det_ginibreRingAngularLower_le hL Y i) 1) hr) _

end NHBandPoisson
