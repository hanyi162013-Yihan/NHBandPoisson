module

public import NHBandPoisson.GinibreFlatPositiveFrameStirling
public import NHBandPoisson.GinibreDenseCalibration

/-! The two deterministic calibration factors approach one uniformly
when the number of blocks is small relative to the width. -/

@[expose] public noncomputable section

namespace NHBandPoisson

private theorem abs_mul_inv_sub_one_le {a b e f : ℝ} (he : 0≤e) (hf : 0≤f)
    (ha : |a-1|≤e) (hb : |b-1|≤f) (hE : e≤1/2) (hF : f≤1/2) :
    |(a*b)⁻¹-1|≤8*(e+f) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h₁ : 1/2≤a := by linarith only [ha'.1,hE]
  have h₂ : 1/2≤b := by linarith only [hb'.1,hF]
  have h₃ : b≤2 := by linarith only [hb'.2,hF]
  have hab : 1/4≤a*b := by
    have h := mul_le_mul h₁ h₂ (by norm_num : (0:ℝ)≤1/2) (by linarith only [h₁])
    linarith only [h]
  have hp : 0<a*b := by linarith only [hab]
  rw [show (a*b)⁻¹-1=(1-a*b)/(a*b) by field_simp [hp.ne'],abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hProd : |1-a*b|≤2*e+f := by
    rw [show 1-a*b=-((a-1)*b+(b-1)) by ring,abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0≤b by linarith only [h₂])]
    have hMul : |a-1| * b ≤ e*2 := mul_le_mul ha h₃ (by linarith only [h₂]) he
    exact add_le_add (hMul.trans_eq (mul_comm e 2)) hb
  refine hProd.trans ?_
  have hq := mul_le_mul_of_nonneg_left hab (show 0≤8*(e+f) by positivity)
  nlinarith only [hf,hq]

set_option maxHeartbeats 4500000 in
theorem exists_ginibreMicroscopicCalibration_abs_sub_one_le (k : ℕ) (hk : 0<k) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (l n : ℕ),k≤n →
      let W := k+n
      let N := W*(l+1)
      let h := (l+1:ℝ)/(W:ℝ)
      let T := ginibreFlatPositiveFramePartition (k:=k) (n:=l) W
      let G := ginibreFlatPositiveFrameGaussianVolume k (l+1) W
      h≤η → |(G/T.toReal)*(ginibreDenseMoment (n*(l+1)) k N/ginibreDenseMoment (N-k) k N)-1|≤C*h := by
  let A := 20*(k:ℝ)*((k:ℝ)^2+1)
  let B := 4*(k:ℝ)^3
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  let η : ℝ := 1/(2*(A+B))
  have hη : 0<η := by unfold η; positivity
  refine ⟨η,8*(A+B),hη,by positivity,?_⟩
  intro l n hn W N h T G hh
  let s := n*(l+1)
  let a := T.toReal/G
  let b := ginibreDenseMoment (N-k) k N/ginibreDenseMoment s k N
  have hW : 0<W := hk.trans_le (Nat.le_add_right k n)
  have hL : 0<l+1 := Nat.succ_pos l
  have hN : 0<N := Nat.mul_pos hW hL
  have h₀ : 0≤h := by unfold h; positivity
  have hSmall : 2*(A+B)*h≤1 := by
    unfold η at hh
    have hpos : 0<2*(A+B) := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp hh
  have hEA : A*h≤1/2 := by nlinarith only [hSmall,mul_nonneg hB.le h₀]
  have hEB : B*h≤1/2 := by nlinarith only [hSmall,mul_nonneg hA.le h₀]
  have ha : |a-1|≤A*h := by
    have he : 10*(k:ℝ)*((k:ℝ)^2+1)*(l+1:ℝ)/((k+n:ℕ):ℝ)≤1 := by
      have he' : 10*(k:ℝ)*((k:ℝ)^2+1)*(l+1:ℝ)/((k+n:ℕ):ℝ)=A*h/2 := by unfold A h W; ring
      rw [he']
      linarith only [hEA]
    have hFlat := abs_ginibreFlatPositiveFramePartition_div_gaussianVolume_sub_one
      (n:=l) (hk.trans_le hn) hn he
    exact hFlat.trans_eq (by unfold A h W; ring)
  have hb : |b-1|≤B*h := by
    have he : 2*(k:ℝ)^3*((l+1:ℕ):ℝ)/(W:ℝ)≤1 := by
      rw [Nat.cast_succ,show 2*(k:ℝ)^3*(l+1:ℝ)/(W:ℝ)=B*h/2 by unfold B h; ring]
      linarith only [hEB]
    have hb := abs_ginibreDenseMoment_ring_calibration_sub_one hW hL
      (show 2*k≤W by unfold W; omega) he
    rw [show W-k=n by unfold W; omega,Nat.cast_succ] at hb
    exact hb.trans_eq (by unfold B h; ring)
  have hBound := abs_mul_inv_sub_one_le (mul_nonneg hA.le h₀) (mul_nonneg hB.le h₀) ha hb hEA hEB
  have he : (G/T.toReal)*(ginibreDenseMoment s k N/ginibreDenseMoment (N-k) k N)=(a*b)⁻¹ := by
    unfold a b
    rw [mul_inv_rev,inv_div,inv_div,mul_comm]
  change |(G/T.toReal)*(ginibreDenseMoment s k N/ginibreDenseMoment (N-k) k N)-1|≤_
  rw [he]
  exact hBound.trans_eq (by ring)

end NHBandPoisson
