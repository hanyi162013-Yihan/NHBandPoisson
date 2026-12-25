module

public import NHBandPoisson.SchurFlagFrameIncrements
public import NHBandPoisson.SchurFlagScalarCoercivity

/-! The ring frame action controls the logarithmic singular values of the increments. -/

@[expose] public noncomputable section

open Matrix Unitary
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype J] [DecidableEq J]

private def pairAverage (M : Matrix J J ℂ) : Matrix J J ℂ :=
  (1/3 : ℂ) • (1 + (2:ℂ) • M)

omit [Fintype J] in
private theorem pairAverage_posDef (M : Matrix J J ℂ) (hM : M.PosDef) :
    (pairAverage M).PosDef :=
  (Matrix.PosDef.one.add (hM.smul (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩))).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

private theorem det_re_pairAverage (M : Matrix J J ℂ) (hM : M.PosDef) :
    (pairAverage M).det.re = ∏ j, ((1 + 2*hM.isHermitian.eigenvalues j)/3) := by
  let U := hM.isHermitian.eigenvectorUnitary
  let eig := hM.isHermitian.eigenvalues
  let D : Matrix J J ℂ := Matrix.diagonal (fun j ↦ (eig j : ℂ))
  let E : Matrix J J ℂ := Matrix.diagonal (fun j ↦ (((1 + 2*eig j)/3 : ℝ) : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hM' : M = F D := hM.isHermitian.spectral_theorem
  have hE : E = pairAverage D := by
    ext a b
    by_cases he : a = b
    · subst b
      simp [E,D,pairAverage,smul_eq_mul,div_eq_mul_inv,mul_comm]
    · simp [E,D,pairAverage,he]
  have h : pairAverage M = F E := by
    rw [hM',hE]
    unfold pairAverage
    rw [map_smul,map_add,map_one,map_smul]
  have hUnit : (↑U : Matrix J J ℂ).det * (↑(star U) : Matrix J J ℂ).det = 1 := by
    rw [← Matrix.det_mul,Unitary.coe_mul_star_self,Matrix.det_one]
  have hd : (F E).det = E.det := by
    unfold F
    rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,← Unitary.coe_star]
    calc
      _ = ((↑U : Matrix J J ℂ).det * (↑(star U) : Matrix J J ℂ).det) * E.det := by ring
      _ = _ := by rw [hUnit,one_mul]
  rw [h,hd]
  unfold E
  rw [Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

private theorem log_det_re_pairAverage_gap (M : Matrix J J ℂ) (hM : M.PosDef) :
    Real.log (pairAverage M).det.re - (2/3)*Real.log M.det.re =
      ∑ j, schurScalarJensenGap (Real.log (hM.isHermitian.eigenvalues j)) := by
  let eig := hM.isHermitian.eigenvalues
  have hp (j : J) : 0 < eig j := hM.eigenvalues_pos j
  have hd : M.det.re = ∏ j, eig j := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    change (∏ j, (eig j : ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rw [det_re_pairAverage M hM,hd,Real.log_prod (fun j _ ↦ by
    have h := hp j
    positivity),Real.log_prod (fun j _ ↦ (hp j).ne'),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold schurScalarJensenGap
  rw [Real.exp_log (hp j)]

def frameMassLogSpectralCost (M : Matrix J J ℂ) (hM : M.PosDef) : ℝ :=
  ∑ j, let s := Real.log (hM.isHermitian.eigenvalues j)
       min (s^2) |s|

def frameMassPairJensenGap (M : Matrix J J ℂ) : ℝ :=
  Real.log ((1/3:ℂ) • (1 + (2:ℂ) • M)).det.re - (2/3)*Real.log M.det.re

private theorem frameMassLogSpectralCost_nonneg (M : Matrix J J ℂ) (hM : M.PosDef) :
    0 ≤ frameMassLogSpectralCost M hM :=
  Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _)

private theorem log_det_re_pairAverage_lower (M : Matrix J J ℂ) (hM : M.PosDef) :
    schurScalarCoercivityConstant * frameMassLogSpectralCost M hM ≤
      Real.log (pairAverage M).det.re - (2/3)*Real.log M.det.re := by
  rw [log_det_re_pairAverage_gap M hM,frameMassLogSpectralCost,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    schurScalarCoercivityConstant_mul_min_le (Real.log (hM.isHermitian.eigenvalues j))

theorem frameMassPairJensenGap_lower (M : Matrix J J ℂ) (hM : M.PosDef) :
    schurScalarCoercivityConstant * frameMassLogSpectralCost M hM ≤ frameMassPairJensenGap M :=
  log_det_re_pairAverage_lower M hM

private theorem log_det_re_frameMassGram_unit_inv (g : (Matrix J J ℂ)ˣ) :
    Real.log (frameMassGram g⁻¹).det.re = -Real.log (frameMassGram g).det.re := by
  let A : Matrix J J ℂ := g
  let B : Matrix J J ℂ := ((g⁻¹ : (Matrix J J ℂ)ˣ) : Matrix J J ℂ)
  have hA : B.det * A.det = 1 := by
    rw [← Matrix.det_mul]
    change ((↑(g⁻¹*g) : Matrix J J ℂ)).det = _
    rw [inv_mul_cancel,Units.val_one,Matrix.det_one]
  have hS : star B.det * star A.det = 1 := by
    have h := congrArg star hA
    rwa [star_mul,star_one,mul_comm] at h
  have hd : (frameMassGram g⁻¹).det * (frameMassGram g).det = 1 := by
    change (B*Bᴴ).det * (A*Aᴴ).det = _
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_conjTranspose]
    calc
      _ = (B.det*A.det)*(star B.det*star A.det) := by ring
      _ = _ := by rw [hA,hS,one_mul]
  have hBpos := Complex.pos_iff.mp (frameMassGram_posDef g⁻¹).det_pos
  have hApos := Complex.pos_iff.mp (frameMassGram_posDef g).det_pos
  have hh := congrArg Complex.re hd
  rw [Complex.mul_re,← hBpos.2,zero_mul,sub_zero,Complex.one_re] at hh
  have h := congrArg Real.log hh
  rw [Real.log_mul hBpos.1.ne' hApos.1.ne',Real.log_one] at h
  linarith only [h]

private theorem log_det_re_threePointAverage_lower
    (U V : Matrix J J ℂ) (hU : U.PosDef) (hV : V.PosDef) :
    (Real.log (pairAverage U).det.re + Real.log (pairAverage V).det.re)/2 ≤
      Real.log ((1/3 : ℂ) • (U + 1 + V)).det.re := by
  let C : Matrix J J ℂ := (1/3 : ℂ) • (U + 1 + V)
  let A : Fin 2 → Matrix J J ℂ := ![pairAverage U,pairAverage V]
  have hA (j : Fin 2) : (A j).PosDef := by
    fin_cases j
    · exact pairAverage_posDef U hU
    · exact pairAverage_posDef V hV
  have hC : C.PosDef := ((hU.add Matrix.PosDef.one).add hV).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hOne : ∑ _ : Fin 2, (1/2 : ℝ) = 1 := by norm_num
  have hSum : ∑ j : Fin 2, (↑(1/2 : ℝ) : ℂ) • A j = C := by
    rw [Fin.sum_univ_two]
    change (↑(1/2 : ℝ) : ℂ) • pairAverage U + (↑(1/2 : ℝ) : ℂ) • pairAverage V =
      (1/3 : ℂ) • (U + 1 + V)
    ext a b
    simp [pairAverage,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have h := sum_mul_log_det_re_le_log_det_re_weighted_sum A hA (fun _ ↦ 1/2)
    (fun _ ↦ by norm_num) hOne C hC hSum
  rw [Fin.sum_univ_two] at h
  change 1/2 * Real.log (pairAverage U).det.re + 1/2 * Real.log (pairAverage V).det.re ≤ _ at h
  linarith only [h]

theorem frameMassLocalJensenGap_lower (U V : Matrix J J ℂ)
    (hU : U.PosDef) (hV : V.PosDef) :
    (schurScalarCoercivityConstant/2) *
        (frameMassLogSpectralCost U hU + frameMassLogSpectralCost V hV) ≤
      Real.log ((1/3 : ℂ) • (U + 1 + V)).det.re -
        (Real.log U.det.re + Real.log V.det.re)/3 := by
  have hu := log_det_re_pairAverage_lower U hU
  have hv := log_det_re_pairAverage_lower V hV
  have h := log_det_re_threePointAverage_lower U V hU hV
  linarith only [hu,hv,h,
    div_mul_eq_mul_div schurScalarCoercivityConstant 2
      (frameMassLogSpectralCost U hU + frameMassLogSpectralCost V hV)]

theorem frameMassLocalJensenGap_lower_pairGaps (U V : Matrix J J ℂ)
    (hU : U.PosDef) (hV : V.PosDef) :
    (frameMassPairJensenGap U + frameMassPairJensenGap V)/2 ≤
      Real.log ((1/3 : ℂ) • (U + 1 + V)).det.re -
        (Real.log U.det.re + Real.log V.det.re)/3 := by
  have h := log_det_re_threePointAverage_lower U V hU hV
  unfold frameMassPairJensenGap
  change ((Real.log ((1/3:ℂ) • (1 + (2:ℂ) • U)).det.re) +
    (Real.log ((1/3:ℂ) • (1 + (2:ℂ) • V)).det.re))/2 ≤ _ at h
  linarith only [h]

theorem frameMassAction_lower_bound_increments [Fintype I] (e : Equiv.Perm I)
    (H : I → (Matrix J J ℂ)ˣ) :
    (schurScalarCoercivityConstant/2) * ∑ i,
      frameMassLogSpectralCost (frameMassGram (frameMassIncrement e H i))
        (frameMassGram_posDef _) ≤
      frameMassAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) := by
  let g := frameMassIncrement e H
  let U (i : I) := frameMassGram (g (e.symm i))⁻¹
  let V (i : I) := frameMassGram (g i)
  let β (i : I) := frameMassLogSpectralCost (V i) (frameMassGram_posDef _)
  let φ (i : I) := Real.log (frameMassIncrementAverage e H i).det.re
  let L (M : Matrix J J ℂ) := Real.log M.det.re
  let c := schurScalarCoercivityConstant
  have hSite (i : I) : (c/2)*β i + (L (U i) + L (V i))/3 ≤ φ i := by
    have h₀ : β i ≤ frameMassLogSpectralCost (U i) (frameMassGram_posDef _) + β i :=
      le_add_of_nonneg_left (frameMassLogSpectralCost_nonneg _ _)
    have h₁ := frameMassLocalJensenGap_lower (U i) (V i)
      (frameMassGram_posDef _) (frameMassGram_posDef _)
    exact le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left h₀
      (half_pos schurScalarCoercivityConstant_pos).le).trans h₁)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hSite i)
  have he (i : I) : L (U i) = -L (V (e.symm i)) := log_det_re_frameMassGram_unit_inv _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hSum
  rw [Finset.sum_add_distrib] at hSum
  simp_rw [he] at hSum
  rw [Finset.sum_neg_distrib,Equiv.sum_comp e.symm (fun i ↦ L (V i)),neg_add_cancel,
    zero_div,add_zero] at hSum
  have hEq := frameMassMarkedAction_eq_increments e H 0
  simp only [frameMassMarkedAction,zero_mul,add_zero] at hEq
  rw [hEq]
  exact hSum

end NHBandPoisson
