module

public import NHBandPoisson.CrossoverResolventDifference
public import NHBandPoisson.CrossoverRingUngaugeSums

/-! The true local inverse can be frozen in the same unitary gauge.
The error vanishes with the local chart deviations, uniformly in length. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin k
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "U[" k "]" => ComplexUnitary (F[k])
local notation "I[" k "," l "]" => (J[l]×(F[k]×F[k]))
local notation "N[" k "," l "]" => Matrix (I[k,l]⊕I[k,l]) (I[k,l]⊕I[k,l]) ℂ

private theorem sum_norm_ginibreRingAugmentedBanded_le {k l : ℕ} (A : N[k,l])
    (hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance
      (ginibreRingAugmentedSite (k:=k) i) (ginibreRingAugmentedSite (k:=k) j)) 1 A)
    {s : ℝ} (hs : 0≤s) (h : ∀ i j, ‖A i j‖≤s) :
    let C := 3*(Fintype.card ((F[k]×F[k])⊕(F[k]×F[k])):ℝ)*s
    (∀ i, (∑ j, ‖A i j‖)≤C) ∧ (∀ j, (∑ i, ‖A i j‖)≤C) := by
  intro C
  let G := F[k]×F[k]
  let e : J[l]×(G⊕G)≃I[k,l]⊕I[k,l] := Equiv.prodSumDistrib _ _ _
  have he (i : J[l]×(G⊕G)) : ginibreRingAugmentedSite (e i)=i.1 := by
    rcases i with ⟨i,x|x⟩ <;> rfl
  refine ⟨fun i ↦ ?_,fun j ↦ ?_⟩
  · rw [← Equiv.sum_comp e]
    have h := sum_ginibrePeriodicBandWeights_le (ginibreRingAugmentedSite i) 1
      (fun j ↦ ‖A i (e j)‖) hs (fun j ↦ h i (e j)) (fun j hj ↦ by
        have hFar : 1<cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite (e j)) := by
          rwa [he]
        rw [hBand i (e j) hFar,norm_zero])
    simpa only [C,G,Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using h
  · rw [← Equiv.sum_comp e]
    have h := sum_ginibrePeriodicBandWeights_le (ginibreRingAugmentedSite j) 1
      (fun i ↦ ‖A (e i) j‖) hs (fun i ↦ h (e i) j) (fun i hi ↦ by
        have hFar : 1<cyclicBlockDistance (ginibreRingAugmentedSite (e i)) (ginibreRingAugmentedSite j) := by
          rwa [he,cyclicBlockDistance_comm]
        rw [hBand (e i) j hFar,norm_zero])
    simpa only [C,G,Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using h

set_option maxHeartbeats 4000000 in
theorem exists_crossoverRingUngaugedAugmented_inverse_freezing (k : ℕ) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ C > (0:ℝ), ∀ ε>0, ∃ d>0, ∀ (l : ℕ) (a : ℂ), δ≤1-‖a‖^2 →
    ∀ (g h R : J[l]→M[k]) (u : J[l]→U[k]),
    (∀ i, ‖g i-1‖≤d) → (∀ i, ‖h i-1‖≤d) →
    (∀ i, ‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d) →
    (∀ i j, cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary u i j-1‖≤d) →
    let A := ginibreRingUngaugedAugmented g h R u a
    let A₀ := crossoverRingUngaugeAugmented u (ginibreRingGaugedAugmentedFlat l k a)
    IsUnit A.det ∧ IsUnit A₀.det ∧
    (∀ i, (∑ j, ‖A⁻¹ i j‖)≤C ∧ (∑ j, ‖A₀⁻¹ i j‖)≤C) ∧
    (∀ j, (∑ i, ‖A⁻¹ i j‖)≤C ∧ (∑ i, ‖A₀⁻¹ i j‖)≤C) ∧
    ‖A⁻¹-A₀⁻¹‖≤ε ∧ (∀ i, (∑ j, ‖(A⁻¹-A₀⁻¹) i j‖)≤ε) ∧
    (∀ j, (∑ i, ‖(A⁻¹-A₀⁻¹) i j‖)≤ε) := by
  obtain ⟨d₀,C,ρ,hd₀,hC,_,_,Hinv⟩ := exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart k hk hδ
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  let K := (k:ℝ)^2*C
  refine ⟨K,mul_pos (sq_pos_of_pos hk₀) hC,?_⟩
  intro ε hε
  let c := 3*(Fintype.card ((F[k]×F[k])⊕(F[k]×F[k])):ℝ)
  have hc : 0<c := mul_pos (by norm_num) (by
    have h : Nonempty ((F[k]×F[k])⊕(F[k]×F[k])) :=
      ⟨.inl (⟨0,hk⟩,⟨0,hk⟩)⟩
    exact_mod_cast @Fintype.card_pos _ _ h)
  let s := ε/((k:ℝ)^2*(C*c*C))
  have hs : 0<s := div_pos hε (mul_pos (sq_pos_of_pos hk₀) (mul_pos (mul_pos hC hc) hC))
  obtain ⟨d₁,hd₁,Hentry⟩ := exists_ginibreRingGaugedAugmented_entry_near k hk hs
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
  intro l a ha g h R u hg hh hR hU A A₀
  let _ : Nonempty (F[k]) := ⟨⟨0,hk⟩⟩
  let T := ginibreRingGaugedAugmented g h R u a
  let T₀ := ginibreRingGaugedAugmentedFlat l k a
  have hFlat (i j : J[l]) : ginibreRingRelativeUnitary (fun _ ↦ (1:U[k])) i j=1 := by
    change ginibreRingRelativeUnitary (fun _ : J[l] ↦ (1:U[k])) i i=1
    exact ginibreRingRelativeUnitary_self _ i
  obtain ⟨hT,_,_,_,hTC,hTR⟩ := Hinv l a ha g h R u
    (fun i ↦ (hg i).trans (min_le_left _ _)) (fun i ↦ (hh i).trans (min_le_left _ _))
    (fun i ↦ (hR i).trans (min_le_left _ _)) (fun i j hij ↦ (hU i j hij).trans (min_le_left _ _))
  obtain ⟨hT₀,_,_,_,hT₀C,hT₀R⟩ := Hinv l a ha (fun _ ↦ (1:M[k])) (fun _ ↦ 1)
    (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • 1) (fun _ ↦ 1)
    (fun _ ↦ by simpa only [sub_self,norm_zero] using hd₀.le)
    (fun _ ↦ by simpa only [sub_self,norm_zero] using hd₀.le)
    (fun _ ↦ by simpa only [sub_self,norm_zero] using hd₀.le)
    (fun i j _ ↦ by simpa only [hFlat i j,sub_self,norm_zero] using hd₀.le)
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hEntry := Hentry l a ha₁ g h R u
    (fun i ↦ (hg i).trans (min_le_right _ _)) (fun i ↦ (hh i).trans (min_le_right _ _))
    (fun i ↦ (hR i).trans (min_le_right _ _)) (fun i j hij ↦ (hU i j hij).trans (min_le_right _ _))
  have hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance
      (ginibreRingAugmentedSite (k:=k) i) (ginibreRingAugmentedSite (k:=k) j)) 1 (T-T₀) := by
    intro i j hFar
    have hZeroT : T i j=0 := ginibreBandedWithin_ringGaugedAugmented g h R u a _ _ hFar
    have hZero : T₀ i j=0 := ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _ _ _ hFar
    rw [Matrix.sub_apply,hZeroT,hZero,sub_zero]
  obtain ⟨hDiffR,hDiffC⟩ := sum_norm_ginibreRingAugmentedBanded_le (T-T₀) hBand hs.le hEntry
  have hD_nonneg : 0≤c*s := mul_nonneg hc.le hs.le
  obtain ⟨hIR,hIC⟩ := ginibreMatrix_inverse_sub_inverse_sums_le T₀ T hT₀ hT hC.le hC.le hD_nonneg
    hT₀R hTR hT₀C hTC
    (fun i ↦ by simpa only [norm_sub_rev,Matrix.sub_apply] using hDiffR i)
    (fun j ↦ by simpa only [norm_sub_rev,Matrix.sub_apply] using hDiffC j)
  have hMA : A=crossoverRingUngaugeAugmented u T := (crossoverRingUngaugeAugmented_eq g h R u a).symm
  have hAinv : A⁻¹=crossoverRingUngaugeInverse u T⁻¹ := by rw [hMA,inv_crossoverRingUngaugeAugmented]
  have hA₀inv : A₀⁻¹=crossoverRingUngaugeInverse u T₀⁻¹ := inv_crossoverRingUngaugeAugmented u T₀
  have hEq : A⁻¹-A₀⁻¹=crossoverRingUngaugeInverse u (T⁻¹-T₀⁻¹) := by
    rw [hAinv,hA₀inv,crossoverRingUngaugeInverse_sub]
  obtain ⟨hAR,hAC⟩ := crossoverRingUngaugeInverse_sums_le u hk T⁻¹ hC.le hTR hTC
  obtain ⟨hA₀R,hA₀C⟩ := crossoverRingUngaugeInverse_sums_le u hk T₀⁻¹ hC.le hT₀R hT₀C
  have hD : 0≤C*(c*s)*C := mul_nonneg (mul_nonneg hC.le hD_nonneg) hC.le
  obtain ⟨hResR,hResC⟩ := crossoverRingUngaugeInverse_sums_le u hk (T⁻¹-T₀⁻¹) hD hIR hIC
  have hScale : (k:ℝ)^2*(C*(c*s)*C)=ε := by
    unfold s
    field_simp [hC.ne',hc.ne',hk₀.ne']
    <;> ring
  rw [hScale,← hEq] at hResR hResC
  refine ⟨hMA ▸ isUnit_det_crossoverRingUngaugeAugmented u T hT,
    isUnit_det_crossoverRingUngaugeAugmented u T₀ hT₀,?_,?_,?_,hResR,hResC⟩
  · rw [hAinv,hA₀inv]
    exact fun i ↦ ⟨hAR i,hA₀R i⟩
  · rw [hAinv,hA₀inv]
    exact fun j ↦ ⟨hAC j,hA₀C j⟩
  · exact (l2_norm_le_ginibreComplexSchurTest _ hε.le hε.le hResR hResC).trans_eq
      (by rw [← sq,Real.sqrt_sq hε.le])

end NHBandPoisson
