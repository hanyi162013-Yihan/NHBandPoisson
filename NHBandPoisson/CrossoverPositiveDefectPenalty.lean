module

public import NHBandPoisson.CrossoverScalarFrameLimit
public import NHBandPoisson.OpenPathEnergySupportingLine

/-! A positive pair that touches a defect retains a uniform
quadratic penalty for small increments and a linear penalty for
large increments, as used in Section 16. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverDefectPenalty (x : ℝ) : ℝ := min (x^2) |x|

private theorem log_add_inv_sub_one_nonneg {x : ℝ} (hx : 0<x) :
    0≤Real.log x+x⁻¹-1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith only [h]

set_option maxHeartbeats 3200000 in
private theorem crossoverLogMeanExp_defect_penalty (p x : ℝ) :
    (crossoverDefectPenalty p+crossoverDefectPenalty x)/400≤
      Real.log (neighborhoodRatio p x/3)-(x-p)/3 := by
  let M := max 0 (max (-p) x)
  let m := (x-p)/3
  let d := M-m
  let S := Real.exp (-p-m)+Real.exp (-m)+Real.exp (x-m)
  have hM₀ : 0≤M := le_max_left _ _
  have hM₁ : -p≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : x≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0≤d := by unfold d m; linarith only [hM₀,hM₁,hM₂]
  have hP : |p|≤3*d := by
    apply abs_le.mpr
    unfold d m
    constructor <;> linarith only [hM₀,hM₁,hM₂]
  have hX : |x|≤3*d := by
    apply abs_le.mpr
    unfold d m
    constructor <;> linarith only [hM₀,hM₁,hM₂]
  have hSq : p^2+x^2≤18*d^2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg p) hP 2
    have hx := pow_le_pow_left₀ (abs_nonneg x) hX 2
    rw [sq_abs] at hp hx
    nlinarith only [hp,hx]
  have hMax : M=0 ∨ M= -p ∨ M=x := by
    unfold M
    rcases le_total (max (-p) x) 0 with h|h
    · exact Or.inl (max_eq_left h)
    · rw [max_eq_right h]
      rcases le_total x (-p) with h'|h'
      · exact Or.inr (Or.inl (max_eq_left h'))
      · exact Or.inr (Or.inr (max_eq_right h'))
  have hExp : Real.exp d≤S := by
    rcases hMax with h|h|h
    all_goals unfold d S; rw [h]
    · rw [zero_sub]
      linarith only [Real.exp_nonneg (-p-m),Real.exp_nonneg (x-m)]
    · linarith only [Real.exp_nonneg (-m),Real.exp_nonneg (x-m)]
    · linarith only [Real.exp_nonneg (-p-m),Real.exp_nonneg (-m)]
  have hS : 3+d^2/2≤S := by
    have hQ := Real.quadratic_le_exp_of_nonneg hd
    rcases hMax with h|h|h
    · have he : d= -m := by unfold d; rw [h,zero_sub]
      rw [congrArg Real.exp he] at hQ
      unfold S
      linarith only [Real.add_one_le_exp (-p-m),Real.add_one_le_exp (x-m),hQ,
        show 3*m=x-p by unfold m; ring,he]
    · have he : d= -p-m := by unfold d; rw [h]
      rw [congrArg Real.exp he] at hQ
      unfold S
      linarith only [Real.add_one_le_exp (-m),Real.add_one_le_exp (x-m),hQ,
        show 3*m=x-p by unfold m; ring,he]
    · have he : d=x-m := by unfold d; rw [h]
      rw [congrArg Real.exp he] at hQ
      unfold S
      linarith only [Real.add_one_le_exp (-p-m),Real.add_one_le_exp (-m),hQ,
        show 3*m=x-p by unfold m; ring,he]
  have hS₀ : 0<S/3 := by unfold S; positivity
  have hLog : Real.log (neighborhoodRatio p x/3)-m=Real.log (S/3) := by
    have hA : S/3=(neighborhoodRatio p x/3)/Real.exp m := by
      unfold S neighborhoodRatio
      simp only [Real.exp_sub,Real.exp_neg]
      field_simp
      ring
    rw [hA,Real.log_div (by positivity [neighborhoodRatio_pos p x]) (Real.exp_ne_zero _),Real.log_exp]
  change _≤Real.log (neighborhoodRatio p x/3)-m
  rw [hLog]
  by_cases hSmall : d≤4
  · have hT : 0<(1+d^2/6:ℝ) := by positivity
    have hA : 1+d^2/6≤S/3 := by linarith only [hS]
    have hLog' := Real.log_le_log hT hA
    have hL := log_add_inv_sub_one_nonneg hT
    have hT' : 1+d^2/6≤22/6 := by
      have hD := pow_le_pow_left₀ hd hSmall 2
      linarith only [hD]
    have hB : d^2/22≤(d^2/6)/(1+d^2/6) := by
      calc
        d^2/22=(d^2/6)/(22/6) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT hT' 
    have hC : (d^2/6)/(1+d^2/6)=1-(1+d^2/6)⁻¹ := by
      field_simp
      ring
    rw [hC] at hB
    have hPenalty : crossoverDefectPenalty p+crossoverDefectPenalty x≤p^2+x^2 :=
      add_le_add (min_le_left _ _) (min_le_left _ _)
    linarith only [hPenalty,hSq,hB,hL,hLog',sq_nonneg d]
  · have hL' : Real.log (Real.exp d/3)≤Real.log (S/3) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hExp (by norm_num))
    rw [Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp] at hL'
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have hPenalty : crossoverDefectPenalty p+crossoverDefectPenalty x≤|p|+|x| :=
      add_le_add (min_le_right _ _) (min_le_right _ _)
    linarith only [hL',h3,hP,hX,hPenalty,lt_of_not_ge hSmall]

theorem crossoverScalarFrameStepEnergy_defectPenalty_le {δ q : ℝ}
    (hδ : 0≤δ) (hq : 0≤q) (hBulk : q≤1-δ) (p x : ℝ) :
    (δ/400)*(crossoverDefectPenalty p+crossoverDefectPenalty x)≤
      crossoverScalarFrameStepEnergy q p x := by
  let A := neighborhoodRatio p x/3
  have hA : 0<A := by unfold A; positivity [neighborhoodRatio_pos p x]
  have hPenalty : 0≤crossoverDefectPenalty p+crossoverDefectPenalty x := by
    unfold crossoverDefectPenalty
    positivity
  have hLog := crossoverLogMeanExp_defect_penalty p x
  have hQ := log_add_inv_sub_one_nonneg hA
  have hEq : crossoverScalarFrameStepEnergy q p x=
      (1-q)*(Real.log A-(x-p)/3)+q*(Real.log A+A⁻¹-1) := by
    unfold crossoverScalarFrameStepEnergy localEnergy ratioEnergy A
    rw [inv_div]
    ring
  rw [hEq]
  calc
    _ ≤ ((1-q)/400)*(crossoverDefectPenalty p+crossoverDefectPenalty x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hBulk]) (by norm_num)) hPenalty
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hLog (by linarith only [hδ,hBulk] : 0≤1-q)
      have h₀ := mul_nonneg hq hQ
      change _≤(1-q)*(Real.log (neighborhoodRatio p x/3)-(x-p)/3)+q*(Real.log A+A⁻¹-1)
      nlinarith only [h,h₀]

end NHBandPoisson
