module

public import NHBandPoisson.SchurFlagFrameAction
public import NHBandPoisson.HermitianConePairWeight

/-! The ring action dominates a product of adjacent cone-increment weights. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder ENNReal

namespace NHBandPoisson

variable {I : Type*} {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def hermitianConePairGap (A B : M) : ℝ :=
  Real.log ((hermitianConePairAverage A B).det.re) -
    ((1/3)*Real.log A.det.re + (2/3)*Real.log B.det.re)

theorem hermitianConePairGap_nonneg {A B : M} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ hermitianConePairGap A B := by
  let C : Fin 2 → M := ![A,B]
  let p : Fin 2 → ℝ := ![1/3,2/3]
  have hC (i : Fin 2) : (C i).PosDef := by fin_cases i <;> assumption
  have hp i : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have hsum : ∑ i, p i = 1 := by norm_num [p,Fin.sum_univ_two]
  have hAvg : (∑ i, (p i : ℂ) • C i) = hermitianConePairAverage A B := by
    rw [Fin.sum_univ_two]
    change ((1/3:ℝ):ℂ) • A + ((2/3:ℝ):ℂ) • B = _
    unfold hermitianConePairAverage
    rw [smul_add,smul_smul]
    norm_num [Complex.ofReal_div]
  have h := sum_mul_log_det_re_le_log_det_re_weighted_sum C hC p hp hsum _
    (hermitianConePairAverage_posDef hA hB) hAvg
  rw [Fin.sum_univ_two] at h
  change (1/3)*Real.log A.det.re + (2/3)*Real.log B.det.re ≤ _ at h
  exact sub_nonneg.mpr h

theorem hermitianConePairWeight_eq_exp {A B : M} (hA : A.PosDef) (hB : B.PosDef) (w : ℕ) :
    hermitianConePairWeight w A B =
      ENNReal.ofReal (Real.exp (-(3*(w:ℝ))*hermitianConePairGap A B)) := by
  let a := A.det.re
  let b := B.det.re
  let c := (hermitianConePairAverage A B).det.re
  have ha : 0 < a := (Complex.pos_iff.mp hA.det_pos).1
  have hb : 0 < b := (Complex.pos_iff.mp hB.det_pos).1
  have hc : 0 < c := (Complex.pos_iff.mp (hermitianConePairAverage_posDef hA hB).det_pos).1
  have hr : 0 < a*b^2/c^3 := by positivity
  unfold hermitianConePairWeight hermitianConePairGap
  congr 1
  change (a*b^2/c^3)^w = Real.exp (-(3*(w:ℝ))*(Real.log c - ((1/3)*Real.log a+(2/3)*Real.log b)))
  rw [← Real.exp_log (pow_pos hr w),Real.log_pow,Real.log_div (by positivity : a*b^2 ≠ 0)
    (pow_ne_zero _ hc.ne'),Real.log_mul ha.ne' (pow_ne_zero _ hb.ne'),Real.log_pow,Real.log_pow]
  congr 1
  ring

private theorem log_det_re_frameMassThreePointAverage_lower (e : Equiv.Perm I) (A : I → M)
    (hA : ∀ i, (A i).PosDef) (i : I) :
    (Real.log (hermitianConePairAverage (A i) (A (e.symm i))).det.re +
      Real.log (hermitianConePairAverage (A i) (A (e i))).det.re)/2 ≤
        Real.log (frameMassThreePointAverage e A i).det.re := by
  let C : Fin 2 → M :=
    ![hermitianConePairAverage (A i) (A (e.symm i)),hermitianConePairAverage (A i) (A (e i))]
  have hC (j : Fin 2) : (C j).PosDef := by
    fin_cases j <;> exact hermitianConePairAverage_posDef (hA _) (hA _)
  have hsum : ∑ _ : Fin 2, (1/2:ℝ) = 1 := by norm_num
  have hAvg : ∑ j, ((1/2:ℝ):ℂ) • C j = frameMassThreePointAverage e A i := by
    rw [Fin.sum_univ_two]
    change ((1/2:ℝ):ℂ) • hermitianConePairAverage (A i) (A (e.symm i)) +
      ((1/2:ℝ):ℂ) • hermitianConePairAverage (A i) (A (e i)) = _
    unfold hermitianConePairAverage frameMassThreePointAverage
    ext a b
    simp [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have h := sum_mul_log_det_re_le_log_det_re_weighted_sum C hC (fun _ ↦ 1/2)
    (fun _ ↦ by norm_num) hsum _ (frameMassThreePointAverage_posDef e A hA i) hAvg
  rw [Fin.sum_univ_two] at h
  change (1/2)*Real.log (hermitianConePairAverage (A i) (A (e.symm i))).det.re +
    (1/2)*Real.log (hermitianConePairAverage (A i) (A (e i))).det.re ≤ _ at h
  linarith

theorem frameMassAction_half_sum_pairGap_le [Fintype I] (e : Equiv.Perm I) (A : I → M)
    (hA : ∀ i, (A i).PosDef) :
    (∑ i, hermitianConePairGap (A i) (A (e i)))/2 ≤
      frameMassAction A (frameMassThreePointAverage e A) := by
  let f (i : I) := Real.log (A i).det.re
  let P (i : I) := hermitianConePairGap (A i) (A (e i))/2
  let D (i : I) := Real.log (frameMassThreePointAverage e A i).det.re
  have h (i : I) : P i + f i/3 + f (e.symm i)/3 + f (e i)/3 ≤ D i := by
    have h1 := log_det_re_frameMassThreePointAverage_lower e A hA i
    have h2 := hermitianConePairGap_nonneg (hA i) (hA (e.symm i))
    dsimp only [P,f,D,hermitianConePairGap] at *
    linarith only [h1,h2]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,Equiv.sum_comp] at hs
  unfold frameMassAction
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  change (∑ i, P i) ≤ (∑ i,D i)-(∑ i,f i)
  linarith only [hs]

theorem exp_neg_mul_frameMassAction_le_prod_pairWeight [Fintype I] (e : Equiv.Perm I)
    (A : I → M) (hA : ∀ i, (A i).PosDef) {W w : ℕ} (hw : 6*w ≤ W) :
    ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction A (frameMassThreePointAverage e A))) ≤
      ∏ i, hermitianConePairWeight w (A i) (A (e i)) := by
  let G := frameMassAction A (frameMassThreePointAverage e A)
  let D (i : I) := hermitianConePairGap (A i) (A (e i))
  have hG : (∑ i, D i)/2 ≤ G := frameMassAction_half_sum_pairGap_le e A hA
  have hD : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ ↦ hermitianConePairGap_nonneg (hA i) (hA (e i))
  have hW : 6*(w:ℝ) ≤ W := by exact_mod_cast hw
  have hScale : 3*(w:ℝ)*(∑ i, D i) ≤ (W:ℝ)*G := by
    calc
      _ = (6*(w:ℝ))*((∑ i, D i)/2) := by ring
      _ ≤ (W:ℝ)*((∑ i, D i)/2) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  simp_rw [hermitianConePairWeight_eq_exp (hA _) (hA _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _),← Real.exp_sum,← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by change -(W:ℝ)*G ≤ -(3*(w:ℝ))*(∑ i,D i); linarith))

end NHBandPoisson
