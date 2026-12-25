module

public import NHBandPoisson.RingBlockMassSecondOrderIdentity
public import NHBandPoisson.OpenPathGaussianWeightedQuadraticEnvelope

/-! The finite scaled entropy and participation deficits are ordered.
Their size is bounded both by the width and by an exponential of the path norm. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem ringBlockMassSecondOrderObservation_order (k : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (y : RingIncrements (k+1)) :
    let O := ringBlockMassSecondOrderObservation k W y
    0 ≤ O.2 ∧ O.2 ≤ O.1 ∧ O.1 ≤ W := by
  let p := normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y)
  let M : ℝ := (k+1:ℕ)
  let H := ∑ j, p j*Real.log (M*p j)
  let S := M*(∑ j, p j^2)-1
  have hM : 0 < M := by dsimp [M]; positivity
  have hp (j : Fin (k+1)) : 0 < p j := by
    unfold p normalizedProfileBlockMass
    exact div_pos (pinnedProfileMass_pos _ _)
      (Finset.sum_pos (fun j _ ↦ pinnedProfileMass_pos _ j) Finset.univ_nonempty)
  have hSum : ∑ j, p j = 1 := sum_normalizedProfileBlockMass _
  have hp₁ (j : Fin (k+1)) : p j ≤ 1 := hSum ▸
    Finset.single_le_sum (fun i _ ↦ (hp i).le) (Finset.mem_univ j)
  have hH₀ : 0 ≤ H := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ Real.self_sub_one_le_mul_log (mul_nonneg hM.le (hp j).le))
    have hLeft : (∑ j, (M*p j-1)) = 0 := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hSum,mul_one]
      simp [M]
    have hRight : (∑ j, (M*p j)*Real.log (M*p j)) = M*H := by
      unfold H
      simp only [Finset.mul_sum,mul_assoc]
    rw [hLeft,hRight] at h
    exact (mul_nonneg_iff_of_pos_left hM).mp h
  have hHS : H ≤ S := by
    calc
      _ ≤ ∑ j, p j*(M*p j-1) := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (mul_pos hM (hp j))) (hp j).le
      _ = _ := by
        unfold S
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hSum]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hSM : S ≤ M := by
    have hP : ∑ j, p j^2 ≤ 1 := hSum ▸ Finset.sum_le_sum fun j _ ↦ by
      rw [pow_two]
      exact mul_le_of_le_one_right (hp j).le (hp₁ j)
    unfold S
    have h := mul_le_mul_of_nonneg_left hP hM.le
    linarith only [h]
  change 0 ≤ W/M*H ∧ W/M*H ≤ W/M*S ∧ W/M*S ≤ W
  refine ⟨mul_nonneg (div_nonneg hW hM.le) hH₀,
    mul_le_mul_of_nonneg_left hHS (div_nonneg hW hM.le),?_⟩
  exact (mul_le_mul_of_nonneg_left hSM (div_nonneg hW hM.le)).trans_eq
    (div_mul_cancel₀ _ hM.ne')

private theorem abs_ringBlockMassFluctuationReadout_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    |ringBlockMassFluctuationReadout ℓ s f t| ≤ 2*‖f‖*Real.exp (2*‖f‖) := by
  let b := s*‖f‖
  let E := exponentialPath s f
  let m := ringPathSiteMean ℓ E
  have hb : 0 ≤ b := mul_nonneg hs.le (norm_nonneg _)
  have hm : 0 < m := ringPathSiteMean_exponentialPath_pos hℓ s f
  have hF (t : unitInterval) : |s*f t| ≤ b := by
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t) hs.le
  have hLB (t : unitInterval) : Real.exp (-b) ≤ E t := by
    rw [show E t = Real.exp (s*f t) from rfl,Real.exp_le_exp]
    exact neg_le_of_abs_le (hF t)
  have hmLB : Real.exp (-b) ≤ m := by
    rw [show m = ringPathSiteMean ℓ E from rfl,ringPathSiteMean_apply]
    have hℓ' : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hℓ
    apply (le_div_iff₀ hℓ').mpr
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) fun j _ ↦ hLB (quadraticRingSiteTime j))
  have hmInv : m⁻¹ ≤ Real.exp b := by
    have h := inv_anti₀ (Real.exp_pos (-b)) hmLB
    simpa only [← Real.exp_neg,neg_neg] using h
  have hExp : Real.exp b-1 ≤ b*Real.exp b := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) (Real.exp_nonneg b)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith only [h]
  have hNear (t : unitInterval) : |(E-1) t| ≤ b*Real.exp b := by
    change |Real.exp (s*f t)-1| ≤ _
    exact (abs_exp_sub_one_le_exp_sub_one_of_abs_le (hF t)).trans hExp
  have hMean : |m-1| ≤ b*Real.exp b := by
    simpa only [map_sub,ringPathSiteMean_one hℓ,m] using abs_ringPathSiteMean_le hℓ (E-1) hNear
  have hDiff : |E t-m| ≤ 2*(b*Real.exp b) := by
    rw [show E t-m = (E t-1)-(m-1) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hNear t) hMean).trans_eq (by ring))
  rw [ringBlockMassFluctuationReadout_apply]
  change |(E t/m-1)/s| ≤ _
  rw [show E t/m-1 = (E t-m)/m by field_simp [hm.ne'],abs_div,abs_div,abs_of_pos hm,abs_of_pos hs]
  calc
    _ ≤ 2*(b*Real.exp b)/m/s :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hDiff hm.le) hs.le
    _ = (2*‖f‖*Real.exp b)*m⁻¹ := by dsimp [b]; field_simp [hs.ne']
    _ ≤ (2*‖f‖*Real.exp b)*Real.exp b :=
      mul_le_mul_of_nonneg_left hmInv (by positivity)
    _ = 2*‖f‖*Real.exp (2*b) := by rw [mul_assoc,← Real.exp_add,← two_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs₁) (by norm_num)

theorem ringBlockMassSecondOrderObservation_fst_le_norm_exponential
    (k : ℕ) {W : ℝ} (hW : 0 < W) (hLength : ((k+1:ℕ):ℝ) ≤ W)
    (y : RingIncrements (k+1)) :
    let T := ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ)))
    (ringBlockMassSecondOrderObservation k W y).1 ≤ 8*Real.exp (5*‖T y‖) := by
  intro T
  let ℓ := k+1
  let M : ℝ := ℓ
  let s := Real.sqrt (M/W)
  let f := ringBlockMassFluctuationReadout ℓ s (T y)
  have hM : 0 < M := by dsimp [M,ℓ]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hM hW)
  have hs₁ : s ≤ 1 := by
    have h := Real.sqrt_le_sqrt ((div_le_one hW).mpr hLength)
    simpa only [Real.sqrt_one] using h
  have hBound (t : unitInterval) : |(f^2) t| ≤ (2*‖T y‖*Real.exp (2*‖T y‖))^2 := by
    rw [ContinuousMap.pow_apply,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_ringBlockMassFluctuationReadout_le (Nat.succ_pos k) hs hs₁ (T y) t) 2
  have hMean := abs_ringPathSiteMean_le (Nat.succ_pos k) (f^2) hBound
  have hObs : (ringBlockMassSecondOrderObservation k W y).1 = ringPathSiteMean ℓ (f^2) :=
    (congrArg Prod.fst (ringBlockMassSecondOrderReadout_eq_observation k hW y)).symm
  rw [hObs]
  have hPoly : ‖T y‖^2 ≤ 2*Real.exp ‖T y‖ := by
    have h := Real.pow_div_factorial_le_exp ‖T y‖ (norm_nonneg _) 2
    norm_num at h
    linarith only [h]
  calc
    _ ≤ (2*‖T y‖*Real.exp (2*‖T y‖))^2 := (le_abs_self _).trans hMean
    _ = 4*‖T y‖^2*Real.exp (4*‖T y‖) := by rw [mul_pow,mul_pow,← Real.exp_nat_mul]; push_cast; ring
    _ ≤ 4*(2*Real.exp ‖T y‖)*Real.exp (4*‖T y‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (by norm_num)) (Real.exp_nonneg _)
    _ = _ := by
      rw [show 4*(2*Real.exp ‖T y‖)*Real.exp (4*‖T y‖) =
        8*(Real.exp ‖T y‖*Real.exp (4*‖T y‖)) by ring,← Real.exp_add]
      apply congrArg (fun r : ℝ ↦ 8*Real.exp r)
      ring

end NHBandPoisson
