module

public import NHBandPoisson.GrowingDensityHessianGreen

/-! A residual outside a padded window contributes only an exponentially
small amount to its interior solution of the homogeneous Hessian equation. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem growingDensityHessianGreen_convolution_leftInverse {q δ M : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hqδ : q ≤ 1-δ) (s : ℤ → ℝ)
    (hs : ∀ j, |s j| ≤ M) (i : ℤ) :
    (∑' j, growingDensityHessianGreen q (i-j)*growingDensityHessian q s j) = s i := by
  let a := 2*(2-q)/9
  let b := (1-2*q)/9
  let G := growingDensityHessianGreen q
  let F (j : ℤ) := G (i-j)*s j
  let L (j : ℤ) := G (i-j)*s (j-1)
  let R (j : ℤ) := G (i-j)*s (j+1)
  have hF : Summable F := summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ s hs i
  have hL : Summable L :=
    summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ (fun j ↦ s (j-1)) (fun _ ↦ hs _) i
  have hR : Summable R :=
    summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ (fun j ↦ s (j+1)) (fun _ ↦ hs _) i
  have hShiftL : (∑' j,L j) = ∑' j,G (i-1-j)*s j := by
    rw [← (Equiv.addRight (1:ℤ)).tsum_eq L]
    apply tsum_congr
    intro j
    change G (i-(j+1))*s (j+1-1) = _
    rw [add_sub_cancel_right,show i-(j+1)=i-1-j by omega]
  have hShiftR : (∑' j,R j) = ∑' j,G (i+1-j)*s j := by
    rw [← (Equiv.addRight (-1:ℤ)).tsum_eq R]
    apply tsum_congr
    intro j
    change G (i-(j+(-1)))*s (j+(-1)+1) = _
    rw [show j+(-1)+1=j by omega,show i-(j+(-1))=i+1-j by omega]
  have hSplit (j : ℤ) : G (i-j)*growingDensityHessian q s j=a*F j+b*L j+b*R j := by
    unfold growingDensityHessian F L R a b
    ring
  change (∑' j,G (i-j)*growingDensityHessian q s j)=s i
  simp_rw [hSplit]
  rw [((hF.mul_left a).add (hL.mul_left b)).tsum_add (hR.mul_left b),
    (hF.mul_left a).tsum_add (hL.mul_left b),tsum_mul_left,tsum_mul_left,tsum_mul_left,hShiftL,hShiftR]
  exact growingDensityHessianGreen_convolution_rightInverse hq hδ hδ₁ hqδ s hs i

private theorem tsum_int_geometric_tail_le {ρ : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1) (m : ℕ) :
    (∑' j : ℤ, if m≤j.natAbs then ρ^j.natAbs else 0) ≤ 2*(ρ^m*(1-ρ)⁻¹) := by
  let F (n : ℕ) := if m≤n then ρ^n else 0
  have hF₀ (n : ℕ) : 0≤F n := by unfold F; split_ifs <;> positivity
  have hF : Summable F := (summable_geometric_of_lt_one hρ₀ hρ₁).of_nonneg_of_le hF₀
    (fun n ↦ by unfold F; split_ifs; exact le_rfl; exact pow_nonneg hρ₀ _)
  have hFN : (∑' n,F n)=ρ^m*(1-ρ)⁻¹ := by
    have h := hF.sum_add_tsum_nat_add m
    have hZero : (∑ j ∈ Finset.range m,F j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
    have hShift (n : ℕ) : F (n+m)=ρ^m*ρ^n := by
      unfold F
      rw [ite_eq_left (by omega),add_comm,pow_add]
    rw [hZero,zero_add] at h
    rw [← h]
    simp_rw [hShift,tsum_mul_left,tsum_geometric_of_lt_one hρ₀ hρ₁]
  have hPlusS : Summable (fun n ↦ F (n+1)) := (summable_nat_add_iff 1).mpr hF
  have hPlus : (∑' n,F (n+1))≤∑' n,F n := by
    have h := hF.sum_add_tsum_nat_add 1
    simp only [Finset.range_one,Finset.sum_singleton] at h
    linarith only [h,hF₀ 0]
  let f (j : ℤ) := F j.natAbs
  have hfNat : (fun n : ℕ ↦ f n)=F := by funext n; simp [f]
  have hfNeg : (fun n : ℕ ↦ f (-(n:ℤ)))=F := by funext n; simp [f]
  have hf : Summable f := by rw [summable_int_iff_summable_nat_and_neg,hfNat,hfNeg]; exact ⟨hF,hF⟩
  change (∑' j,f j)≤_
  rw [← tsum_nat_add_neg_add_one hf]
  have hTerm (n : ℕ) : f n+f (-((n:ℤ)+1))=F n+F (n+1) := by
    have he : (n:ℤ)+1=((n+1:ℕ):ℤ) := by simp
    simp only [f,he,Int.natAbs_natCast,Int.natAbs_neg]
  simp_rw [hTerm]
  rw [hF.tsum_add hPlusS,← hFN]
  linarith only [hPlus]

private theorem summable_growingDensityGeometricTail {ρ : ℝ} (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    (m : ℕ) : Summable (fun j : ℤ ↦ if m≤j.natAbs then ρ^j.natAbs else 0) := by
  have hG := summable_geometric_of_lt_one hρ₀ hρ₁
  have hF : Summable (fun n : ℕ ↦ if m≤n then ρ^n else 0) :=
    hG.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs; exact le_rfl; exact pow_nonneg hρ₀ _)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_natCast,Int.natAbs_neg] using And.intro hF hF

theorem tsum_abs_growingDensityHessianGreen_tail_le {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ₁ : δ≤1) (hqδ : q≤1-δ) (m : ℕ) :
    (∑' j : ℤ, if m≤j.natAbs then |growingDensityHessianGreen q j| else 0) ≤
      (72/δ^2)*(1-δ/2)^m := by
  let ρ := 1-δ/2
  let G := growingDensityHessianGreen q
  let c := 18/δ
  have hc : 0≤c := by unfold c; positivity
  have hρ₀ : 0≤ρ := by unfold ρ; linarith
  have hρ₁ : ρ<1 := by unfold ρ; linarith
  have hF : Summable (fun j : ℤ ↦ if m≤j.natAbs then ρ^j.natAbs else 0) :=
    summable_growingDensityGeometricTail hρ₀ hρ₁ m
  have hS : Summable (fun j : ℤ ↦ if m≤j.natAbs then |G j| else 0) := by
    refine (summable_norm_growingDensityHessianGreen hq hδ hδ₁ hqδ).of_nonneg_of_le
      (fun j ↦ by split_ifs <;> positivity) (fun j ↦ by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _)
  change (∑' j : ℤ, if m≤j.natAbs then |G j| else 0)≤_
  calc
    _ ≤ ∑' j : ℤ,c*(if m≤j.natAbs then ρ^j.natAbs else 0) :=
      hS.tsum_le_tsum (fun j ↦ by
        by_cases hj : m≤j.natAbs
        · simpa only [ite_eq_left hj] using abs_growingDensityHessianGreen_le hq hδ hδ₁ hqδ j
        · simp [hj]) (hF.mul_left c)
    _ ≤ c*(2*(ρ^m*(1-ρ)⁻¹)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_int_geometric_tail_le hρ₀ hρ₁ m) hc
    _ = _ := by
      have he : 1-ρ=δ/2 := by unfold ρ; ring
      rw [he]
      dsimp only [c]
      field_simp
      ring

set_option maxHeartbeats 950000 in
/-- A bounded approximate solution on a padded window is recovered at its
center with uniform error from the residual on that window and an exponentially
attenuated contribution from its complement. -/
theorem growingDensityHessian_localized_inversion_error
    {q δ Cx Cs ε M : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hqδ : q≤1-δ)
    (x s : ℤ → ℝ) (hx : ∀ j, |x j|≤Cx) (hs : ∀ j, |s j|≤Cs)
    (hε : 0≤ε) (hM : 0≤M) (i : ℤ) (m : ℕ)
    (hGlob : ∀ j, |growingDensityHessian q x j-s j|≤M)
    (hLoc : ∀ j, (i-j).natAbs<m → |growingDensityHessian q x j-s j|≤ε) :
    |x i-(∑' j,growingDensityHessianGreen q (i-j)*s j)| ≤
      (72/δ^2)*(ε+M*(1-δ/2)^m) := by
  let G := growingDensityHessianGreen q
  let H := growingDensityHessian q x
  let r (j : ℤ) := H j-s j
  let a := 72/δ^2
  let ρ := 1-δ/2
  let v (j : ℤ) := |G j|
  let t (j : ℤ) := if m≤j.natAbs then |G j| else 0
  let e : ℤ ≃ ℤ :=
    ⟨fun j ↦ i-j,fun j ↦ i-j,fun j ↦ by change i-(i-j)=j; omega,
      fun j ↦ by change i-(i-j)=j; omega⟩
  have hV : Summable v := by
    simpa only [v,G,Real.norm_eq_abs] using summable_norm_growingDensityHessianGreen hq hδ hδ₁ hqδ
  have hT : Summable t := hV.of_nonneg_of_le
    (fun j ↦ by unfold t; split_ifs <;> positivity)
    (fun j ↦ by unfold t v; split_ifs; exact le_rfl; exact abs_nonneg _)
  have hVE : Summable (fun j ↦ v (e j)) := e.summable_iff.mpr hV
  have hTE : Summable (fun j ↦ t (e j)) := e.summable_iff.mpr hT
  have hAbs (j : ℤ) : ‖G (i-j)*r j‖ ≤ ε*v (e j)+M*t (e j) := by
    rw [Real.norm_eq_abs,abs_mul]
    change |G (i-j)| * |r j| ≤ ε * |G (i-j)| + M * (if m≤(i-j).natAbs then |G (i-j)| else 0)
    by_cases hj : m≤(i-j).natAbs
    · have h := mul_le_mul_of_nonneg_right (hGlob j) (abs_nonneg (G (i-j)))
      rw [ite_eq_left hj,mul_comm (|G (i-j)|)]
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hε (abs_nonneg _)))
    · have h := mul_le_mul_of_nonneg_right (hLoc j (lt_of_not_ge hj)) (abs_nonneg (G (i-j)))
      rw [ite_eq_right hj,mul_zero,add_zero,mul_comm (|G (i-j)|)]
      exact h
  have hDom := (hVE.mul_left ε).add (hTE.mul_left M)
  have hNorm : Summable (fun j ↦ ‖G (i-j)*r j‖) :=
    hDom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hAbs
  have hH (j : ℤ) : |H j|≤M+Cs := by
    calc
      _ = |r j+s j| := by simp [r]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hGlob j) (hs j))
  have hH' := summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ H hH i
  have hS := summable_growingDensityHessianGreen_mul_of_bounded hq hδ hδ₁ hqδ s hs i
  have hEq : (∑' j, G (i-j)*r j)=x i-(∑' j,G (i-j)*s j) := by
    simp_rw [r,mul_sub]
    rw [hH'.tsum_sub hS,growingDensityHessianGreen_convolution_leftInverse hq hδ hδ₁ hqδ x hx]
  have hBound : (∑' j,v j)≤a := by
    simpa only [Nat.zero_le,ite_true,pow_zero,mul_one] using
      tsum_abs_growingDensityHessianGreen_tail_le hq hδ hδ₁ hqδ 0
  have hTail : (∑' j,t j)≤a*ρ^m := tsum_abs_growingDensityHessianGreen_tail_le hq hδ hδ₁ hqδ m
  change |x i-(∑' j,G (i-j)*s j)|≤a*(ε+M*ρ^m)
  rw [← hEq,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' j, ‖G (i-j)*r j‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ (∑' j, (ε*v (e j)+M*t (e j))) := hNorm.tsum_le_tsum hAbs hDom
    _ = ε*(∑' j,v j)+M*(∑' j,t j) := by
      rw [(hVE.mul_left ε).tsum_add (hTE.mul_left M),tsum_mul_left,tsum_mul_left,e.tsum_eq,e.tsum_eq]
    _ ≤ ε*a+M*(a*ρ^m) := add_le_add (mul_le_mul_of_nonneg_left hBound hε)
      (mul_le_mul_of_nonneg_left hTail hM)
    _ = _ := by ring

end NHBandPoisson
