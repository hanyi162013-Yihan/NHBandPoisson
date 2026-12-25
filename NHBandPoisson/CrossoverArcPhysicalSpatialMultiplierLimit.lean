module

public import NHBandPoisson.CrossoverArcPhysicalSpatialMultiplier

/-! At microscopic spatial scale the complete spatial multiplier tends to
the exponential occupation factor along any sequence of vanishing increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace NHBandPoisson

theorem tendsto_crossoverArcPhysicalSpatialMultiplier
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) (T : ℝ)
    (A : ∀ j,Finset (Fin (l j+1))) (a : ∀ j,Fin (l j+1)→ℂ)
    (ε : ℕ→ℂ) (w : ℂ) (b y : ∀ j,Fin (l j+1)→ℝ)
    {ρ : ℕ→ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {B d : ℝ}
    (hd : Tendsto (fun j ↦ ((A j).card:ℝ)/(l j+1:ℝ)) atTop (𝓝 d))
    (hInputs : ∀ᶠ j in atTop, 3≤l j+1 ∧ (l j+1:ℝ)≤T*(k j+1:ℝ) ∧
      (k j+1:ℝ)*(l j+1:ℝ)*‖ε j‖^2=1 ∧ (∑ i,b j i)=0 ∧
      ∀ i,|b j i|≤ρ j ∧ |y j i|≤ρ j ∧ ‖a j i‖≤B) :
    let β j i := ε j*a j i
    let g j (i : Fin (l j+1)) : ℂ := if i∈A j then 1 else 0
    let p j := crossoverArcSpatialBlockPinAction (k j+1) (β j) (crossoverArcPhysicalMassShares (b j))
    let G j := 2*(w*conj ((∑ i∈A j,a j i)/(l j+1:ℂ))).re
    Tendsto (fun j ↦ crossoverArcPhysicalSpatialMultiplier (k j) (β j) (g j) (ε j*w) (p j+G j) (b j) (y j)) atTop
      (𝓝 (Complex.exp ((d*‖w‖^2:ℝ):ℂ))) := by
  intro β g p G
  obtain ⟨η,u,C,K,hη,hu,hu',hC,hK,N,H⟩ := exists_norm_crossoverArcPhysicalSpatialMultiplier_sub_occupation_le
  let L (j : ℕ) : ℝ := l j+1
  let W (j : ℕ) : ℝ := k j+1
  let v j := (‖ε j‖*(B+‖w‖))^2
  let z j := u^(k j+1)
  let h j := 2*v j+2*z j
  let e j := (4*ρ j/3)*(B+‖w‖)^2+(Real.exp (ρ j)-Real.exp (-ρ j))*B^2
  let q j := ((A j).card:ℝ)/L j*‖w‖^2
  let M j := crossoverArcPhysicalSpatialMultiplier (k j) (β j) (g j) (ε j*w) (p j+G j) (b j) (y j)
  have hW j : 0<W j := by unfold W; positivity
  have hL j : 1≤L j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hLv : Tendsto (fun j ↦ L j*v j) atTop (𝓝 0) := by
    have h' := (tendsto_inv_atTop_zero.comp hWidth).const_mul ((B+‖w‖)^2)
    rw [mul_zero] at h'
    refine h'.congr' (hInputs.mono fun j hj ↦ ?_)
    have hcal : W j*L j*‖ε j‖^2=1 := hj.2.2.1
    change (B+‖w‖)^2*(W j)⁻¹=L j*v j
    rw [← div_eq_mul_inv,div_eq_iff (hW j).ne']
    unfold v
    linear_combination -(B+‖w‖)^2*hcal
  have hv : Tendsto v atTop (𝓝 0) := squeeze_zero (fun j ↦ sq_nonneg _)
    (fun j ↦ le_mul_of_one_le_left (sq_nonneg _) (hL j)) hLv
  have hWz : Tendsto (fun j ↦ W j*z j) atTop (𝓝 0) := by
    have ht := (tendsto_self_mul_const_pow_of_lt_one hu.le hu').comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ (k j)) hk)
    simpa only [Function.comp_def,W,z,Nat.cast_succ] using ht
  have hLz : Tendsto (fun j ↦ L j*z j) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (zero_le_one.trans (hL j)) (pow_nonneg hu.le _)) _
      (show Tendsto (fun j ↦ T*(W j*z j)) atTop (𝓝 0) by simpa using hWz.const_mul T)
    filter_upwards [hInputs] with j hj
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hj.2.1 (show 0≤z j from pow_nonneg hu.le _)
  have hLh : Tendsto (fun j ↦ L j*h j) atTop (𝓝 0) := by
    have ht := (hLv.const_mul 2).add (hLz.const_mul 2)
    simpa only [mul_zero,add_zero] using ht.congr (fun j ↦ by change 2*(L j*v j)+2*(L j*z j)=L j*(2*v j+2*z j); ring)
  have he : Tendsto e atTop (𝓝 0) := by
    have ht := (((hρ.const_mul 4).div_const 3).mul_const ((B+‖w‖)^2)).add ((hρ.exp.sub hρ.neg.exp).mul_const (B^2))
    simpa [e,← Real.exp_eq_exp_ℝ] using ht
  have hq := hd.mul_const (‖w‖^2)
  have hExp : Tendsto (fun j ↦ Complex.exp (q j:ℂ)) atTop (𝓝 (Complex.exp ((d*‖w‖^2:ℝ):ℂ))) :=
    (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hq)
  let dD j := (2*K)*(L j*h j)
  let dR j := C*(L j*z j)
  have hD : Tendsto dD atTop (𝓝 0) := by simpa [dD] using hLh.const_mul (2*K)
  have hR : Tendsto dR atTop (𝓝 0) := by simpa [dR] using hLz.const_mul C
  have hcost : Tendsto (fun j ↦ Real.exp (q j)*((1+dD j)*(2*e j+Real.exp (e j)*(Real.exp (dR j)-1))+dD j)) atTop (𝓝 0) := by
    have ht := hq.exp.mul ((((tendsto_const_nhds (x:=(1:ℝ))).add hD).mul ((he.const_mul 2).add
      (he.exp.mul (hR.exp.sub_const 1)))).add hD)
    simpa [q,L,← Real.exp_eq_exp_ℝ] using ht
  have hErr : Tendsto (fun j ↦ M j-Complex.exp (q j:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hcost
    have ht := hLh.const_mul K
    rw [mul_zero] at ht
    filter_upwards [hInputs,hk.eventually_ge_atTop N,hρ.eventually_le_const hη,
      hv.eventually_le_const (by norm_num : (0:ℝ)<1/2),ht.eventually_le_const zero_lt_one,
      he.eventually_le_const zero_lt_one] with j hj hjN hjρ hjv hjh hje
    have hh := H (k j) hjN (l j) hj.1 (a j) (A j) (ε j) w (b j) (y j)
      ((abs_nonneg _).trans (hj.2.2.2.2 0).1) hjρ hj.2.2.2.1
      (fun i ↦ ⟨(hj.2.2.2.2 i).1,(hj.2.2.2.2 i).2.1⟩) (fun i ↦ (hj.2.2.2.2 i).2.2) hj.2.2.1 hjv
      (by simpa only [mul_assoc] using hjh) hje
    change ‖M j-Complex.exp (q j:ℂ)‖≤Real.exp (q j)*((1+2*K*L j*h j)*
      (2*e j+Real.exp (e j)*(Real.exp (L j*(C*z j))-1))+2*K*L j*h j) at hh
    have hdEq : dD j=2*K*L j*h j := by unfold dD; ring
    have hrEq : dR j=L j*(C*z j) := by unfold dR; ring
    simpa only [hdEq,hrEq] using hh
  simpa only [sub_add_cancel,zero_add] using hErr.add hExp

end NHBandPoisson
