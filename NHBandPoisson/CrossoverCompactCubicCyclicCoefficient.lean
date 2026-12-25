module

public import NHBandPoisson.GinibreLinearAngularPhase
public import NHBandPoisson.CrossoverCompactFreeHeatCubicCoupling

/-! The cubic's cyclic inverse-filter coefficient differs from the
infinite-filter coefficient by a geometrically small amount. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

theorem abs_crossoverCompactCubicCyclicCoefficient_sub_le
    {a b r : ℝ} (ha : |a|≤r) (hr : r<1) (hb : 1/2≤b) {L : ℕ} (hL : 0<L) :
    let C := 2/(1-r)
    let d := (b*(1-a^L))⁻¹
    |d^3/54-(b⁻¹)^3/54|≤(3*C^3/54)*r^L := by
  intro C d
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have hC : 0<C := div_pos (by norm_num) (sub_pos.mpr hr)
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hPow : |a^L|≤r^L := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hPow₁ : r^L≤r := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hr₀ (pow_le_one₀ hr₀ hr.le)
  have hGap : 1-r≤1-a^L := by linarith only [le_abs_self (a^L),hPow.trans hPow₁]
  have hGap₀ : 0<1-a^L := (sub_pos.mpr hr).trans_le hGap
  have hd₀ : 0<d := inv_pos.mpr (mul_pos hb₀ hGap₀)
  have hd : d≤C := by
    have h := one_div_le_one_div_of_le (half_pos (sub_pos.mpr hr))
      (show (1-r)/2≤b*(1-a^L) by
        rw [show (1-r)/2=(1/2)*(1-r) by ring]
        exact mul_le_mul hb hGap (sub_pos.mpr hr).le hb₀.le)
    simpa only [d,C,one_div,inv_div] using h
  have hbInv : b⁻¹≤C := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hb
    have h₂ : (2:ℝ)≤C :=
      (le_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith only [hr₀])
    exact (show b⁻¹≤2 by simpa only [one_div,inv_div,div_one,inv_inv] using h).trans h₂
  have hDiff : |d-b⁻¹|≤C*r^L := by
    have hEq : d-b⁻¹=d*a^L := by
      dsimp only [d]
      field_simp [hb₀.ne',hGap₀.ne']
      ring
    rw [hEq,abs_mul,abs_of_pos hd₀]
    exact mul_le_mul hd hPow (abs_nonneg _) hC.le
  have hTri : d^2+d*b⁻¹+(b⁻¹)^2≤3*C^2 := by
    have hb₀' := inv_nonneg.mpr hb₀.le
    have h₁ := pow_le_pow_left₀ hd₀.le hd 2
    have h₂ := mul_le_mul hd hbInv hb₀' hC.le
    have h₃ := pow_le_pow_left₀ hb₀' hbInv 2
    nlinarith only [h₁,h₂,h₃]
  have hNonneg : 0≤d^2+d*b⁻¹+(b⁻¹)^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd₀.le (inv_nonneg.mpr hb₀.le))) (sq_nonneg _)
  rw [← sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤54),
    show d^3-(b⁻¹)^3=(d-b⁻¹)*(d^2+d*b⁻¹+(b⁻¹)^2) by ring,abs_mul,abs_of_nonneg hNonneg]
  refine (div_le_div_of_nonneg_right (mul_le_mul hDiff hTri hNonneg
    (mul_nonneg hC.le (pow_nonneg hr₀ _))) (by norm_num)).trans_eq ?_
  ring

theorem crossoverCompactLinearCubicPhase_eq_cyclicAngularSum {k L : ℕ}
    (q W : ℝ) (z : Fin L→Matrix (Fin k) (Fin k) ℂ) :
    let b := 1-ginibreAngularIncrementWeight q
    let a := -ginibreAngularIncrementWeight q/b
    let d := (b*(1-a^L))⁻¹
    crossoverCompactLinearCubicPhase q W z =
      (W*(d^3/54))*∑ i,ginibreCyclicAngularCubic a L z i := by
  intro b a d
  let p := (finRotate L).symm
  let X := ginibreCyclicLinearFilterInverse p (ginibreAngularIncrementWeight q) b L z
  have h : (∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im) =
      (d^3/54)*∑ i,ginibreCyclicAngularCubic a L z i :=
    sum_im_ginibreAngularLogCubic_inverse q (ginibreAngularIncrementWeight q) b z
  change W*(∑ i,(ginibreAngularLogCubic q (X (p i)) (X i)).im)=_
  rw [h,mul_assoc]

end NHBandPoisson
