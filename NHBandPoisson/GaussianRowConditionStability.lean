module

public import NHBandPoisson.GaussianRowConditionNorm

/-! Coupling two conditioned rows with the same Gaussian noise is
Lipschitz in the row coefficients when a pinned coefficient is one. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem gaussianRowAction_normalizedRowCoefficients (a ξ : J → ℂ) :
    gaussianRowAction (normalizedRowCoefficients a) ξ =
      gaussianRowAction a ξ/(gaussianRowNorm a:ℂ) := by
  unfold gaussianRowAction normalizedRowCoefficients
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gaussianRowAtAction_apply_eq_normalized (a ξ : J → ℂ) (z : ℂ)
    (ha : 0<gaussianRowNorm a) (j : J) :
    gaussianRowAtAction a z ξ j =
      ξ j - conj (normalizedRowCoefficients a j)*gaussianRowAction (normalizedRowCoefficients a) ξ +
        conj (normalizedRowCoefficients a j)*z/(gaussianRowNorm a:ℂ) := by
  rw [gaussianRowAction_normalizedRowCoefficients]
  simp only [gaussianRowAtAction,gaussianRowResidual,gaussianRowLift,Pi.add_apply,Pi.sub_apply,
    normalizedRowCoefficients,map_div₀,Complex.conj_ofReal,← gaussianRowNorm_sq,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

theorem norm_gaussianRowAction_normalized_le (a ξ : J → ℂ) (ha : 0<gaussianRowNorm a) :
    ‖gaussianRowAction (normalizedRowCoefficients a) ξ‖ ≤ ∑ j, ‖ξ j‖ := by
  unfold gaussianRowAction
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_normalizedRowCoefficients_le_one a ha j)

theorem norm_gaussianRowAction_normalized_sub_le (a b ξ : J → ℂ)
    (ha : 1≤gaussianRowNorm a) (hb : 1≤gaussianRowNorm b) :
    ‖gaussianRowAction (normalizedRowCoefficients a) ξ -
      gaussianRowAction (normalizedRowCoefficients b) ξ‖≤
      2*gaussianRowNorm (a-b)*∑ j, ‖ξ j‖ := by
  unfold gaussianRowAction
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_normalizedRowCoefficients_sub_le a b ha hb j) (norm_nonneg _)

theorem norm_complexOfReal_inv_sub_inv_le {r s : ℝ} (hr : 1≤r) (hs : 1≤s) :
    ‖(r:ℂ)⁻¹-(s:ℂ)⁻¹‖≤|r-s| := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hP : 1≤r*s := by nlinarith [mul_le_mul_of_nonneg_right hr hs₀.le]
  rw [← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show r⁻¹-s⁻¹=(s-r)/(r*s) by field_simp [hr₀.ne',hs₀.ne'],
    abs_div,abs_of_pos (mul_pos hr₀ hs₀),abs_sub_comm]
  exact div_le_self (abs_nonneg _) hP

theorem norm_gaussianRowAtAction_sub_le (a b ξ : J → ℂ) (z : ℂ)
    (ha : 1≤gaussianRowNorm a) (hb : 1≤gaussianRowNorm b) (j : J) :
    ‖gaussianRowAtAction a z ξ j-gaussianRowAtAction b z ξ j‖ ≤
      (4*(∑ k, ‖ξ k‖)+3*‖z‖)*gaussianRowNorm (a-b) := by
  let U := normalizedRowCoefficients a
  let V := normalizedRowCoefficients b
  let r := gaussianRowNorm a
  let s := gaussianRowNorm b
  let d := gaussianRowNorm (a-b)
  let L := ∑ k, ‖ξ k‖
  let A := gaussianRowAction U ξ
  let B := gaussianRowAction V ξ
  have hr : 0<r := zero_lt_one.trans_le ha
  have hs : 0<s := zero_lt_one.trans_le hb
  have hd : 0≤d := gaussianRowNorm_nonneg _
  have hL : 0≤L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU : ‖conj (U j)‖≤1 := by rw [Complex.norm_conj]; exact norm_normalizedRowCoefficients_le_one a hr j
  have hV : ‖conj (V j)‖≤1 := by rw [Complex.norm_conj]; exact norm_normalizedRowCoefficients_le_one b hs j
  have hUV : ‖conj (U j)-conj (V j)‖≤2*d := by
    rw [← map_sub,Complex.norm_conj]
    exact norm_normalizedRowCoefficients_sub_le a b ha hb j
  have hAct : ‖A-B‖≤2*d*L := norm_gaussianRowAction_normalized_sub_le a b ξ ha hb
  have hActB : ‖B‖≤L := norm_gaussianRowAction_normalized_le b ξ hs
  have hProj : ‖conj (U j)*A-conj (V j)*B‖≤4*L*d := by
    rw [show conj (U j)*A-conj (V j)*B =
        conj (U j)*(A-B)+(conj (U j)-conj (V j))*B by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ 1*(2*d*L)+(2*d)*L := add_le_add
        (mul_le_mul hU hAct (norm_nonneg _) zero_le_one)
        (mul_le_mul hUV hActB (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hInv : ‖(r:ℂ)⁻¹-(s:ℂ)⁻¹‖≤d :=
    (norm_complexOfReal_inv_sub_inv_le ha hb).trans (abs_gaussianRowNorm_sub_le a b)
  have hrInv : ‖(r:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_le_one_of_one_le₀ ha
  have hLift : ‖conj (U j)*z/(r:ℂ)-conj (V j)*z/(s:ℂ)‖≤3*‖z‖*d := by
    rw [show conj (U j)*z/(r:ℂ)-conj (V j)*z/(s:ℂ) =
      (((conj (U j)-conj (V j))*(r:ℂ)⁻¹)+conj (V j)*((r:ℂ)⁻¹-(s:ℂ)⁻¹))*z by simp only [div_eq_mul_inv]; ring,
      norm_mul]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
    simp only [norm_mul]
    calc
      _ ≤ (2*d*1+1*d)*‖z‖ := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul hUV hrInv (norm_nonneg _) (by positivity))
          (mul_le_mul hV hInv (norm_nonneg _) zero_le_one)) (norm_nonneg _)
      _ = _ := by ring
  have he : gaussianRowAtAction a z ξ j-gaussianRowAtAction b z ξ j =
      (conj (U j)*z/(r:ℂ)-conj (V j)*z/(s:ℂ))-(conj (U j)*A-conj (V j)*B) := by
    rw [gaussianRowAtAction_apply_eq_normalized a ξ z hr j,gaussianRowAtAction_apply_eq_normalized b ξ z hs j]
    change ξ j-conj (U j)*A+conj (U j)*z/(r:ℂ) -
      (ξ j-conj (V j)*B+conj (V j)*z/(s:ℂ))=_
    ring
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hLift hProj).trans_eq (by ring))

theorem norm_gaussianRowAtAction_le (a ξ : J → ℂ) (z : ℂ)
    (ha : 1≤gaussianRowNorm a) (j : J) :
    ‖gaussianRowAtAction a z ξ j‖ ≤ ‖ξ j‖+(∑ k, ‖ξ k‖)+‖z‖ := by
  let u := normalizedRowCoefficients a
  let r := gaussianRowNorm a
  have hr : 0<r := zero_lt_one.trans_le ha
  have hu : ‖conj (u j)‖≤1 := by
    rw [Complex.norm_conj]
    exact norm_normalizedRowCoefficients_le_one a hr j
  have hProj : ‖conj (u j)*gaussianRowAction u ξ‖≤∑ k, ‖ξ k‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (norm_gaussianRowAction_normalized_le a ξ hr)
  have hLift : ‖conj (u j)*z/(r:ℂ)‖≤‖z‖ := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hu) hr.le).trans
      (div_le_self (norm_nonneg _) ha)
  rw [gaussianRowAtAction_apply_eq_normalized a ξ z hr j]
  change ‖ξ j-conj (u j)*gaussianRowAction u ξ+conj (u j)*z/(r:ℂ)‖≤_
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hProj)) hLift)

end NHBandPoisson
