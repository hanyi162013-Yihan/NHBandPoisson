module

public import NHBandPoisson.GinibreDiagonalDeterminantExpansion
public import NHBandPoisson.GinibreBorderedDeterminantBound
public import NHBandPoisson.GinibreCayleyMetricBounds
public import NHBandPoisson.SchurFlagDeterminantBounds

/-! The determinant of a small complex radial displacement is dominated by a real positive shift. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

private theorem norm_det_le_card_mul_entry_pow {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {b : ℝ} (hb : 0 ≤ b) (hA : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A.det‖ ≤ ((Fintype.card I:ℝ)*b)^(Fintype.card I) := by
  let d := Fintype.card I
  by_cases hd : 0 < d
  · have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hGram : (Aᴴ*A).trace.re ≤ (d:ℝ)*(d:ℝ)*b^2 := by
      rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
      unfold directionLengthSq
      calc
        _ ≤ ∑ _i : I, ∑ _j : I, b^2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d]; ring
    have hMean : (Aᴴ*A).trace.re/(d:ℝ) ≤ (d:ℝ)*b^2 := by
      apply (div_le_iff₀ hd').mpr
      convert hGram using 1 <;> ring
    have hStep : (Aᴴ*A).trace.re/(d:ℝ) ≤ ((d:ℝ)*b)^2 := by
      apply hMean.trans
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hd'.le]
    have hBound := (norm_det_sq_le_meanGramTrace_pow A hd).trans
      (pow_le_pow_left₀
        (div_nonneg (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1 hd'.le)
        hStep _)
    change ‖A.det‖^2 ≤ (((d:ℝ)*b)^2)^d at hBound
    rw [← pow_mul,Nat.mul_comm 2,pow_mul] at hBound
    have hp : 0 ≤ ((d:ℝ)*b)^d := by positivity
    change ‖A.det‖ ≤ ((d:ℝ)*b)^d
    nlinarith only [hBound,hp,norm_nonneg A.det]
  · have he : d=0 := by omega
    let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp he
    simp [Matrix.det_isEmpty]

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem norm_det_radial_diagonal_add_le (r : F → ℝ) (hr : ∀ i, 0 ≤ r i)
    (E : M) {b : ℝ} (hb : 0 ≤ b) (hE : ∀ i j, ‖E i j‖ ≤ b) :
    ‖(Matrix.diagonal (fun i ↦ (r i:ℂ))+E).det‖ ≤ ∏ i, (r i+(k:ℝ)*b) := by
  rw [add_comm,det_add_diagonal_eq_sum_principal]
  let A (s : Finset F) := (E.submatrix (Subtype.val : s → F) Subtype.val).det
  have hA (s : Finset F) : ‖A s‖ ≤ ((k:ℝ)*b)^s.card := by
    have h := norm_det_le_card_mul_entry_pow (E.submatrix (Subtype.val : s → F) Subtype.val) hb
      (fun i j ↦ hE i.val j.val)
    rw [Fintype.card_coe] at h
    have hCard : (s.card:ℝ) ≤ (k:ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin k)
    exact h.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCard hb) _)
  calc
    _ ≤ ∑ s : Finset F, ‖(∏ i ∈ sᶜ, (r i:ℂ))*A s‖ := norm_sum_le _ _
    _ = ∑ s : Finset F, (∏ i ∈ sᶜ, r i)*‖A s‖ := by
      simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg (hr _)]
    _ ≤ ∑ s : Finset F, ((k:ℝ)*b)^s.card*(∏ i ∈ sᶜ, r i) := by
      apply Finset.sum_le_sum
      intro s _
      rw [mul_comm (((k:ℝ)*b)^s.card)]
      exact mul_le_mul_of_nonneg_left (hA s) (Finset.prod_nonneg (fun i _ ↦ hr i))
    _ = _ := by
      rw [show (∏ i, (r i+(k:ℝ)*b)) = ∏ i : F, ((k:ℝ)*b+r i) from
        Finset.prod_congr rfl (fun _ _ ↦ add_comm _ _),Fintype.prod_add]
      simp only [Finset.prod_const]

theorem norm_det_ginibreRadial_complex_add_le (S E : M) (hS : S.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) (hE : ‖E‖ ≤ b) :
    ‖(S+E).det‖ ≤ (S+((k:ℝ)^3*b:ℝ) • (1:M)).det.re := by
  let U : ComplexUnitary F := hS.isHermitian.eigenvectorUnitary
  let r := hS.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i ↦ (r i:ℂ))
  let E' := U.valᴴ*E*U.val
  let η := (k:ℝ)^3*b
  have hS' : S=U.val*D*U.valᴴ := hS.isHermitian.spectral_theorem
  have hSD : U.valᴴ*S*U.val=D := by
    rw [hS',← Matrix.mul_assoc U.valᴴ (U.val*D) U.valᴴ,← Matrix.mul_assoc U.valᴴ U.val D,
      complexUnitary_conjTranspose_mul U,Matrix.one_mul,Matrix.mul_assoc D U.valᴴ U.val,
      complexUnitary_conjTranspose_mul U,Matrix.mul_one]
  have hMat : U.valᴴ*(S+E)*U.val = D+E' := by
    rw [Matrix.mul_add,Matrix.add_mul,hSD]
  have hN := congrArg (fun A : M ↦ ‖A.det‖) hMat
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,
    norm_det_complexUnitary_eq_one,one_mul,mul_one] at hN
  have hU : ‖U.val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one U)
  have hU' : ‖U.valᴴ‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
    rw [Matrix.conjTranspose_apply,norm_star]
    exact norm_complexUnitary_entry_le_one U j i
  have hE' : ‖E'‖ ≤ (k:ℝ)^2*b := by
    calc
      _ ≤ (k:ℝ)*‖U.valᴴ*E‖*‖U.val‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*((k:ℝ)*‖U.valᴴ‖*‖E‖)*‖U.val‖ := by
        gcongr
        exact norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*((k:ℝ)*1*b)*1 := by gcongr
      _ = _ := by ring
  have hShift : (S+η • (1:M)).det.re = ∏ i, (r i+η) := by
    let V := Unitary.conjStarAlgAut ℂ M U
    let A := Matrix.diagonal (fun i ↦ ((r i+η:ℝ):ℂ))
    have hA : A=D+(η:ℂ) • (1:M) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [A,D]
      · simp [A,D,hij]
    have hV (B : M) : (V B).det=B.det := by
      change (U.val*B*U.valᴴ).det = _
      rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,
        complexUnitary_mul_conjTranspose U,Matrix.det_one,one_mul]
    rw [show η • (1:M) = (η:ℂ) • (1:M) by
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul], hS']
    change (V D+(η:ℂ) • (1:M)).det.re = _
    rw [← map_one V,← map_smul V,← map_add V,← hA,hV]
    unfold A
    rw [Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  rw [hN,hShift]
  have h := norm_det_radial_diagonal_add_le r (fun i ↦ hS.eigenvalues_nonneg i) E'
    (show 0 ≤ (k:ℝ)^2*b by positivity)
    (fun i j ↦ (Matrix.norm_entry_le_entrywise_sup_norm E').trans hE')
  have hη : (k:ℝ)*((k:ℝ)^2*b)=η := by unfold η; ring
  rwa [hη] at h

end NHBandPoisson
