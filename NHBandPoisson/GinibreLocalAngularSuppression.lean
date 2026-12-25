module

public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! Local angular coercivity controls the radial replacement error after angular integration. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "HS" => ginibreHilbertSchmidtSq

def ginibreLocalAngularDeviation (A B : U) : M :=
  (1/3:ℂ) • ((A.val-(1:M))+(B.val-1))

private theorem norm_one_ginibreMatrix_le : ‖(1:M)‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem norm_ginibreLocalAngularDeviation_le (A B : U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ‖A.val-(1:M)‖ ≤ δ) (hB : ‖B.val-(1:M)‖ ≤ δ) :
    ‖ginibreLocalAngularDeviation A B‖ ≤ δ := by
  unfold ginibreLocalAngularDeviation
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := (norm_add_le _ _).trans (add_le_add hA hB)
  linarith only [h,hδ]

private theorem ginibreLocalAngularDeviation_trace_re (A B : U) :
    (ginibreLocalAngularDeviation A B).trace.re =
      -(HS (A.val-1)+HS (B.val-1))/6 := by
  unfold ginibreLocalAngularDeviation
  rw [Matrix.trace_smul,Matrix.trace_add]
  have h : (1/3:ℂ)=((1/3:ℝ):ℂ) := by norm_num
  rw [h]
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.add_re,trace_re_unitary_sub_one_eq_ginibreHilbertSchmidtSq]
  ring

private theorem log_det_ginibreLocalAngularDeviation_le (A B : U)
    {δ q qMax c : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hA : ‖A.val-(1:M)‖ ≤ δ) (hB : ‖B.val-(1:M)‖ ≤ δ)
    (hq : 0 ≤ q) (hqMax : q ≤ qMax) (hqMax' : qMax < 1)
    (hc₀ : c ≤ (1-qMax)/6) (hc₁ : c ≤ 1/18)
    (hcδ : ((k:ℝ)^6+2*(k:ℝ)^4)*δ ≤ c/2)
    (hU : IsUnit ((1:M)+ginibreLocalAngularDeviation A B).det)
    (hInv : ‖((1:M)+ginibreLocalAngularDeviation A B)⁻¹-1‖ ≤ 1) :
    let E := ginibreLocalAngularDeviation A B
    let v := HS (A.val-1)+HS (B.val-1)
    Real.log ‖((1:M)+E).det‖+q*(((1:M)+E)⁻¹-1).trace.re ≤ -(c/2)*v := by
  intro E v
  let X := A.val-(1:M)
  let Y := B.val-(1:M)
  let Γ := (1:M)+E
  have hv : 0 ≤ v := add_nonneg (ginibreHilbertSchmidtSq_nonneg' X) (ginibreHilbertSchmidtSq_nonneg' Y)
  have hδv : v ≤ 2*(k:ℝ)^2*δ^2 := by
    have hx := (ginibreHilbertSchmidtSq_le_sq_norm X).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hA 2) (by positivity))
    have hy := (ginibreHilbertSchmidtSq_le_sq_norm Y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Y) hB 2) (by positivity))
    change HS X+HS Y ≤ _
    linarith
  have hE : ‖E‖ ≤ δ := norm_ginibreLocalAngularDeviation_le A B hδ hA hB
  have hESq : HS E ≤ 2*v/9 := by
    change HS ((1/3:ℂ) • (X+Y)) ≤ _
    rw [ginibreHilbertSchmidtSq_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h := ginibreHilbertSchmidtSq_add_le X Y
    change HS (X+Y) ≤ 2*v at h
    linarith only [h]
  have hHerm : E+Eᴴ = -(1/3:ℂ) • (Xᴴ*X+Yᴴ*Y) := by
    change (1/3:ℂ) • (X+Y)+((1/3:ℂ) • (X+Y))ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
      show star (1/3:ℂ)=1/3 by norm_num,← smul_add]
    rw [show X+Y+(Xᴴ+Yᴴ)=(X+Xᴴ)+(Y+Yᴴ) by abel]
    rw [ginibreUnitary_sub_one_add_adjoint A,ginibreUnitary_sub_one_add_adjoint B]
    rw [← neg_add,smul_neg,neg_smul]
  have hHermN : ‖E+Eᴴ‖ ≤ (k:ℝ)*v/3 := by
    have hAdj (Z : M) : ‖Zᴴ‖ ≤ ‖Z‖ := (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ by
      rw [Matrix.conjTranspose_apply,norm_star]
      exact Matrix.norm_entry_le_entrywise_sup_norm _
    have hX := (norm_mul_matrix_entrywise_le Xᴴ X).trans
      (show (k:ℝ)*‖Xᴴ‖*‖X‖ ≤ (k:ℝ)*HS X from by
        calc
          _ ≤ (k:ℝ)*‖X‖*‖X‖ := by gcongr; exact hAdj X
          _ = (k:ℝ)*‖X‖^2 := by ring
          _ ≤ _ := by gcongr; exact sq_norm_le_ginibreHilbertSchmidtSq X)
    have hY := (norm_mul_matrix_entrywise_le Yᴴ Y).trans
      (show (k:ℝ)*‖Yᴴ‖*‖Y‖ ≤ (k:ℝ)*HS Y from by
        calc
          _ ≤ (k:ℝ)*‖Y‖*‖Y‖ := by gcongr; exact hAdj Y
          _ = (k:ℝ)*‖Y‖^2 := by ring
          _ ≤ _ := by gcongr; exact sq_norm_le_ginibreHilbertSchmidtSq Y)
    rw [hHerm,norm_smul,norm_neg,norm_div,norm_one,Complex.norm_ofNat]
    have h := (norm_add_le _ _).trans (add_le_add hX hY)
    unfold v
    linarith only [h]
  have hHermS : HS (E+Eᴴ)/2 ≤ (k:ℝ)^6*δ*v := by
    have h := (ginibreHilbertSchmidtSq_le_sq_norm (E+Eᴴ)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hHermN 2) (by positivity))
    have hMult := mul_le_mul_of_nonneg_left hδv (show 0 ≤ (k:ℝ)^4*v by positivity)
    have hδsq : δ^2≤δ := by nlinarith
    have hMult' := mul_le_mul_of_nonneg_left hδsq (show 0 ≤ (k:ℝ)^6*v by positivity)
    nlinarith only [h,hMult,hMult',show 0 ≤ (k:ℝ)^6*δ*v by positivity]
  have hInvN : ‖Γ⁻¹‖ ≤ 2 := by
    rw [show Γ⁻¹=Γ⁻¹-(1:M)+1 by abel]
    have hInv' : ‖Γ⁻¹-(1:M)‖ ≤ 1 := hInv
    exact (norm_add_le _ _).trans ((add_le_add hInv' norm_one_ginibreMatrix_le).trans_eq (by norm_num))
  have hCub : ‖Γ⁻¹*E^3‖ ≤ 2*(k:ℝ)^3*‖E‖^3 := by
    have hSq := norm_mul_matrix_entrywise_le E E
    have hP : ‖E^3‖ ≤ (k:ℝ)^2*‖E‖^3 := by
      rw [pow_succ E 2,pow_two E]
      calc
        _ ≤ (k:ℝ)*‖E*E‖*‖E‖ := norm_mul_matrix_entrywise_le _ _
        _ ≤ (k:ℝ)*((k:ℝ)*‖E‖*‖E‖)*‖E‖ := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (k:ℝ)*‖Γ⁻¹‖*‖E^3‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*2*((k:ℝ)^2*‖E‖^3) := by gcongr
      _ = _ := by ring
  have hErr : - (Γ⁻¹*E^3).trace.re ≤ 2*(k:ℝ)^4*δ*v := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (Γ⁻¹*E^3).trace)).1
    have hTrace := (norm_trace_le_card_mul_entrywise_norm (Γ⁻¹*E^3)).trans
      (mul_le_mul_of_nonneg_left hCub (by positivity))
    have hE₂ := (sq_norm_le_ginibreHilbertSchmidtSq E).trans hESq
    have h3 : ‖E‖^3 ≤ δ*v := by
      rw [pow_succ,mul_comm δ v]
      refine mul_le_mul (hE₂.trans ?_) hE (norm_nonneg _) hv
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(k:ℝ)^4 by positivity)
    nlinarith only [h1,hTrace,h4]
  have hTrace : (Γ⁻¹-1).trace.re = -E.trace.re + HS (E+Eᴴ)/2-HS E-(Γ⁻¹*E^3).trace.re := by
    change (((1:M)+E)⁻¹-1).trace.re = _
    rw [ginibre_nonsing_inv_sub_one_eq_cubic_remainder E hU,Matrix.trace_sub,Matrix.trace_add,
      Matrix.trace_neg,Complex.sub_re,Complex.add_re,Complex.neg_re,pow_two]
    have h := ginibreHilbertSchmidtSq_add_adjoint_eq E
    linarith
  have hMain : (1-q)*E.trace.re+(1/2-q)*HS E ≤ -c*v := by
    have hTr := ginibreLocalAngularDeviation_trace_re A B
    change E.trace.re = -v/6 at hTr
    rw [hTr]
    by_cases hq' : q ≤ 1/2
    · have hh := mul_le_mul_of_nonneg_left hESq (sub_nonneg.mpr hq')
      have hc' := mul_le_mul_of_nonneg_right hc₁ hv
      have hqv := mul_nonneg hq hv
      nlinarith only [hh,hc',hqv]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hq'))
        (ginibreHilbertSchmidtSq_nonneg' E)
      have hh' := mul_le_mul_of_nonneg_right
        (show c ≤ (1-q)/6 by linarith only [hc₀,hqMax]) hv
      nlinarith only [hh,hh']
  have hR : q*(HS (E+Eᴴ)/2-(Γ⁻¹*E^3).trace.re) ≤ (c/2)*v := by
    have h1 : HS (E+Eᴴ)/2-(Γ⁻¹*E^3).trace.re ≤ ((k:ℝ)^6+2*(k:ℝ)^4)*δ*v := by
      linarith only [hHermS,hErr,show ((k:ℝ)^6+2*(k:ℝ)^4)*δ*v =
        (k:ℝ)^6*δ*v+2*(k:ℝ)^4*δ*v by ring]
    calc
      _ ≤ q*(((k:ℝ)^6+2*(k:ℝ)^4)*δ*v) := mul_le_mul_of_nonneg_left h1 hq
      _ ≤ ((k:ℝ)^6+2*(k:ℝ)^4)*δ*v := mul_le_of_le_one_left (by positivity) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcδ hv
  have hLog := trace_re_log_det_norm_le E hU
  change Real.log ‖Γ.det‖+q*(Γ⁻¹-1).trace.re ≤ _
  rw [hTrace]
  linarith only [hLog,hMain,hR,
    show q*(-E.trace.re+HS (E+Eᴴ)/2-HS E-(Γ⁻¹*E^3).trace.re) =
      -q*E.trace.re-q*HS E+q*(HS (E+Eᴴ)/2-(Γ⁻¹*E^3).trace.re) by ring]

/-- The scalar angular exponent loses a fixed multiple of the squared neighboring increments. -/
theorem exists_ginibreLocalAngularLog_le {qMax : ℝ} (hqMax : qMax < 1) :
    ∃ δ > 0, ∃ c > 0, ∀ A B : U,
      ‖A.val-(1:M)‖ ≤ δ → ‖B.val-(1:M)‖ ≤ δ →
      ∀ q : ℝ, 0 ≤ q → q ≤ qMax →
      let Γ := (1:M)+ginibreLocalAngularDeviation A B
      IsUnit Γ.det ∧
        Real.log ‖Γ.det‖ + q*(Γ⁻¹-1).trace.re ≤ -c*(HS (A.val-1)+HS (B.val-1)) := by
  let c := min ((1-qMax)/6) (1/18)
  let Z := (k:ℝ)^6+2*(k:ℝ)^4
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  obtain ⟨r,hr,hInv⟩ := exists_ginibreInverse_near_one (k:=k) zero_lt_one
  let δ := min r (min 1 (c/(2*(1+Z))))
  have hZ : 0 ≤ Z := by positivity
  have hδ : 0 < δ := lt_min hr (lt_min zero_lt_one (by positivity))
  have hδr : δ ≤ r := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : Z*δ ≤ c/2 := by
    have hd : δ ≤ c/(2*(1+Z)) := (min_le_right _ _).trans (min_le_right _ _)
    have hd' := (le_div_iff₀ (by positivity : 0 < 2*(1+Z))).mp hd
    nlinarith only [hd',hδ.le]
  refine ⟨δ,hδ,c/2,by positivity,?_⟩
  intro A B hA hB q hq hq' Γ
  have hΓ : ‖Γ-(1:M)‖ ≤ r := by
    rw [show Γ-(1:M)=ginibreLocalAngularDeviation A B by unfold Γ; abel]
    exact (norm_ginibreLocalAngularDeviation_le A B hδ.le hA hB).trans hδr
  obtain ⟨hU,hI⟩ := hInv _ hΓ
  exact ⟨hU,log_det_ginibreLocalAngularDeviation_le A B hδ.le hδ₁ hA hB hq hq' hqMax
    (min_le_left _ _) (min_le_right _ _) hδc hU hI.le⟩

end NHBandPoisson
