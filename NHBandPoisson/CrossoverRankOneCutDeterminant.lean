module

public import NHBandPoisson.CrossoverRankOneLocalDeterminant
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The comparison operator for the defect estimate is uniformly
invertible after the exceptional increments are set to zero. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem sq_add_six_le (a b c d e f : ℝ) :
    (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
    (fun _ ↦ (1:ℝ)) ![a,b,c,d,e,f]
  simp only [one_mul,one_pow,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ] at h
  convert h using 1 <;> ring

theorem norm_crossoverScalarRadial_sub_flat_le {q p x : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hPx : |p|+|x| ≤ 1) :
    let T := crossoverRankOneAngularFactor p x
    ‖(1-(q:ℂ)/T)-(1-(q:ℂ))‖ ≤ |p|+|x| := by
  intro T
  have hT : ‖T-1‖≤(|p|+|x|)/3 := norm_crossoverRankOneAngularFactor_sub_one_le p x
  have hNorm : 1/2 ≤ ‖T‖ := by
    have h := norm_add_le T (1-T)
    rw [add_sub_cancel, norm_one,norm_sub_rev] at h
    linarith only [h,hT,hPx]
  have hT₀ : T ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hNorm)
  rw [show (1-(q:ℂ)/T)-(1-(q:ℂ))=(q:ℂ)*(T-1)/T by field_simp; ring,
    norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le hNorm)).mpr
  calc
    _ ≤ 1*((|p|+|x|)/3) := mul_le_mul hq₁ hT (norm_nonneg _) (by norm_num)
    _ ≤ (|p|+|x|)*(1/2) := by linarith only [abs_nonneg p,abs_nonneg x]
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm (by positivity)

set_option maxHeartbeats 1400000 in
/-- The radial perturbation may be the exponentially small
difference between the exact regular means and their saddle
values. The bound does not impose either sum constraint on the
modified increments. -/
theorem exists_crossoverRankOneCutDeterminant_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 < K ∧ ∀ (l : ℕ), 3 ≤ l+1 →
      ∀ a : ℂ, δ ≤ 1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (R : Fin (l+1) → ℂ) (t : ℝ),
      0 ≤ t → t ≤ ε → (∀ i, |b i| ≤ ε ∧ |y i| ≤ ε) →
      let q := ‖a‖^2
      let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
      (∀ i, ‖R i-(1-(q:ℂ)/T i)‖ ≤ t) →
      let D := crossoverRankOneLocalGauged b y R a
      IsUnit D.det ∧ ‖D⁻¹‖ ≤ K ∧ ‖D.det‖ ≤ ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
        Real.exp (C*(|∑ i, b i|+(∑ i, (b i)^2)+(∑ i, (y i)^2)+((l+1:ℕ):ℝ)*t)) := by
  obtain ⟨η,C,K,hη,hC,hK,H⟩ := exists_crossoverRankOneLocalDeterminant_abs_le hδ
  let ε := min (η/6) (1/2)
  refine ⟨ε,20*C,K,lt_min (by positivity) (by norm_num),by positivity,hK,?_⟩
  intro l hl a ha b y R t ht hte hSize q T hR D
  let p := (finRotate (l+1)).symm
  let n := finRotate (l+1)
  let r (i : Fin (l+1)) := |b (p i)|+|b i|+|b (n i)|+|y (p i)|+|y i|+t
  have hY (i : Fin (l+1)) : |y (p i)|+|y i| ≤ 1 := by
    have hε₁ : ε ≤ 1/2 := min_le_right _ _
    linarith only [(hSize (p i)).2,(hSize i).2,hε₁]
  have hq : 0 ≤ q := sq_nonneg _
  have hq₁ : q ≤ 1 := by unfold q; linarith only [ha,hδ]
  have hR₀ (i : Fin (l+1)) : ‖R i-((1-q:ℝ):ℂ)‖ ≤ t+(|y (p i)|+|y i|) := by
    calc
      _ = ‖(R i-(1-(q:ℂ)/T i))+((1-(q:ℂ)/T i)-(1-(q:ℂ)))‖ := by
        rw [Complex.ofReal_sub,Complex.ofReal_one]
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add (hR i) (norm_crossoverScalarRadial_sub_flat_le hq hq₁ (hY i)))
  have hr (i : Fin (l+1)) : 0 ≤ r i ∧ r i ≤ η := by
    refine ⟨by unfold r; positivity,?_⟩
    have hεη : ε ≤ η/6 := min_le_left _ _
    unfold r
    linarith only [(hSize (p i)).1,(hSize i).1,(hSize (n i)).1,(hSize (p i)).2,
      (hSize i).2,hte,hεη]
  have hFields (i : Fin (l+1)) : |b (p i)|≤r i ∧ |b i|≤r i ∧ |b (n i)|≤r i ∧
      |y i|≤r i ∧ ‖R i-((1-q:ℝ):ℂ)‖≤r i := by
    unfold r
    refine ⟨?_,?_,?_,?_,(hR₀ i).trans ?_⟩ <;>
      linarith only [abs_nonneg (b (p i)),abs_nonneg (b i),abs_nonneg (b (n i)),
        abs_nonneg (y (p i)),abs_nonneg (y i),ht]
  have hSumR : ‖∑ i, (R i-((1-q:ℝ):ℂ))‖ ≤ 2*(∑ i, (y i)^2)+((l+1:ℕ):ℝ)*t := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one]
    have he (i : Fin (l+1)) : R i-(1-(q:ℂ)) =
        ((1-(q:ℂ)/T i)-(1-(q:ℂ)))+(R i-(1-(q:ℂ)/T i)) := by abel
    simp only [he,Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add
      (norm_sum_crossoverRankOneEffectiveRadials_sub_flat_le p y hq hq₁ hY) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun i _ ↦ hR i).trans_eq ?_
    simp [Finset.sum_const,nsmul_eq_mul]
  have hr₂ : (∑ i, (r i)^2) ≤ 18*(∑ i, (b i)^2)+12*(∑ i, (y i)^2)+6*((l+1:ℕ):ℝ)*t := by
    have ht₁ : t ≤ 1 := hte.trans ((min_le_right _ _).trans (by norm_num))
    have ht₂ : t^2 ≤ t := by rw [pow_two]; exact mul_le_of_le_one_right ht ht₁
    calc
      _ ≤ ∑ i, 6*((b (p i))^2+(b i)^2+(b (n i))^2+(y (p i))^2+(y i)^2+t) := by
        apply Finset.sum_le_sum
        intro i _
        have hS := sq_add_six_le (|b (p i)|) (|b i|) (|b (n i)|) (|y (p i)|) (|y i|) t
        simp only [sq_abs] at hS
        exact hS.trans (by gcongr)
      _ = _ := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp p (fun i ↦ (b i)^2),
          Equiv.sum_comp n (fun i ↦ (b i)^2),Equiv.sum_comp p (fun i ↦ (y i)^2),
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  let U := 2*(∑ i, (y i)^2)+((l+1:ℕ):ℝ)*t
  obtain ⟨⟨hInv,hK'⟩,hDet⟩ := H l hl a ha b y R r hr hFields U (by unfold U; positivity) hSumR
  refine ⟨hInv,hK',hDet.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold U
  calc
    _ ≤ C*(20*(|∑ i, b i|+(∑ i, (b i)^2)+(∑ i, (y i)^2)+((l+1:ℕ):ℝ)*t)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith only [hr₂,abs_nonneg (∑ i, b i),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (l+1)))) (fun i _ ↦ sq_nonneg (b i)),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (l+1)))) (fun i _ ↦ sq_nonneg (y i)),
        mul_nonneg (show 0 ≤ ((l+1:ℕ):ℝ) by positivity) ht]
    _ = _ := by ring

end NHBandPoisson
