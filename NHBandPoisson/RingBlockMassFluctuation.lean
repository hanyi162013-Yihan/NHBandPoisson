module

public import NHBandPoisson.RingInterpolationMean
public import NHBandPoisson.ProfileAnnulusCounting

/-! On paths of bounded norm, exponentiating and normalizing a small
log profile has first variation equal to the centered log profile. -/

@[expose] public noncomputable section

open scoped BigOperators Topology

namespace NHBandPoisson

def ringPathSiteMean (ℓ : ℕ) : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  ((ℓ:ℝ)⁻¹) • ∑ j : Fin ℓ, ContinuousMap.evalCLM ℝ (quadraticRingSiteTime j)

theorem ringPathSiteMean_apply (ℓ : ℕ) (f : C(unitInterval, ℝ)) :
    ringPathSiteMean ℓ f = (∑ j : Fin ℓ, f (quadraticRingSiteTime j))/(ℓ:ℝ) := by
  simp only [ringPathSiteMean,smul_apply,sum_apply,smul_eq_mul,
    ContinuousMap.evalCLM_apply,div_eq_mul_inv,mul_comm]

theorem ringPathSiteMean_one {ℓ : ℕ} (hℓ : 0 < ℓ) : ringPathSiteMean ℓ 1 = 1 := by
  rw [ringPathSiteMean_apply]
  simp only [ContinuousMap.one_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,div_self (show (ℓ:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hℓ.ne')]

theorem abs_ringPathSiteMean_le {ℓ : ℕ} (hℓ : 0 < ℓ) (f : C(unitInterval, ℝ))
    {M : ℝ} (hBound : ∀ t, |f t| ≤ M) : |ringPathSiteMean ℓ f| ≤ M := by
  rw [ringPathSiteMean_apply,abs_div,abs_of_nonneg (show 0 ≤ (ℓ:ℝ) from Nat.cast_nonneg ℓ)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ)).mpr
  calc
    _ ≤ ∑ j : Fin ℓ, |f (quadraticRingSiteTime j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin ℓ, M := Finset.sum_le_sum fun _ _ ↦ hBound _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

def unitIntervalCenteredPath : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ContinuousLinearMap.id ℝ _-unitIntervalPathMean.smulRight (1 : C(unitInterval, ℝ))

theorem unitIntervalCenteredPath_apply (f : C(unitInterval, ℝ)) (t : unitInterval) :
    unitIntervalCenteredPath f t = f t-unitIntervalPathMean f := by
  simp [unitIntervalCenteredPath]

def exponentialPath (ε : ℝ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (⟨Real.exp,Real.continuous_exp⟩ : C(ℝ, ℝ)).comp (ε • f)

@[simp] theorem exponentialPath_apply (ε : ℝ) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    exponentialPath ε f t = Real.exp (ε*f t) := rfl

theorem continuous_exponentialPath (ε : ℝ) : Continuous (exponentialPath ε) :=
  (⟨Real.exp,Real.continuous_exp⟩ : C(ℝ, ℝ)).continuous_postcomp.comp (continuous_id.const_smul ε)

/-- Rescaled departure of the block mass from the uniform mass, using
the same normalization at every point of the continuous path. -/
def ringBlockMassFluctuationReadout (ℓ : ℕ) (ε : ℝ) (f : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  let E := exponentialPath ε f
  ε⁻¹ • ((ringPathSiteMean ℓ E)⁻¹ • E-1)

theorem ringBlockMassFluctuationReadout_apply (ℓ : ℕ) (ε : ℝ)
    (f : C(unitInterval, ℝ)) (t : unitInterval) :
    ringBlockMassFluctuationReadout ℓ ε f t =
      (Real.exp (ε*f t)/ringPathSiteMean ℓ (exponentialPath ε f)-1)/ε := by
  simp only [ringBlockMassFluctuationReadout,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul,exponentialPath_apply,div_eq_mul_inv]
  rw [mul_comm ε⁻¹,mul_comm (ringPathSiteMean ℓ (exponentialPath ε f))⁻¹]

theorem ringPathSiteMean_exponentialPath_pos {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ε : ℝ) (f : C(unitInterval, ℝ)) : 0 < ringPathSiteMean ℓ (exponentialPath ε f) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  rw [ringPathSiteMean_apply]
  exact div_pos (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty) (Nat.cast_pos.mpr hℓ)

theorem continuous_ringBlockMassFluctuationReadout {ℓ : ℕ} (hℓ : 0 < ℓ) (ε : ℝ) :
    Continuous (ringBlockMassFluctuationReadout ℓ ε) := by
  have hE := continuous_exponentialPath ε
  have hA := (ringPathSiteMean ℓ).continuous.comp hE
  have hInv : Continuous (fun f ↦ (ringPathSiteMean ℓ (exponentialPath ε f))⁻¹) :=
    hA.inv₀ fun f ↦ (ringPathSiteMean_exponentialPath_pos hℓ ε f).ne'
  exact ((hInv.smul hE).sub continuous_const).const_smul ε⁻¹

set_option maxHeartbeats 6800000 in
theorem norm_ringBlockMassFluctuation_sub_centered_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hSmall : 4*ε*M ≤ 1)
    (f : C(unitInterval, ℝ)) (hf : ‖f‖ ≤ M)
    (hMean : ringPathSiteMean ℓ f = unitIntervalPathMean f) :
    ‖ringBlockMassFluctuationReadout ℓ ε f-unitIntervalCenteredPath f‖ ≤ 12*ε*M^2 := by
  let E := exponentialPath ε f
  let H := ringPathSiteMean ℓ
  let R := E-1-ε • f
  let A := H E
  let m := H f
  let b := H R
  have hf₀ (t : unitInterval) : |f t| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm t).trans hf
  have hεf (t : unitInterval) : |ε*f t| ≤ ε*M := by
    rw [abs_mul,abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hf₀ t) hε.le
  have hεf₁ (t : unitInterval) : |ε*f t| ≤ 1 := (hεf t).trans (by linarith)
  have hRE (t : unitInterval) : |R t| ≤ (ε*M)^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (hεf₁ t)
    change |Real.exp (ε*f t)-1-ε*f t| ≤ _
    exact h.trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hεf t) 2)
  have hb : |b| ≤ (ε*M)^2 := abs_ringPathSiteMean_le hℓ R hRE
  have hm : |m| ≤ M := abs_ringPathSiteMean_le hℓ f hf₀
  have hA : |A-1| ≤ 2*ε*M := by
    have h : |ringPathSiteMean ℓ (E-1)| ≤ 2*ε*M := by
      apply abs_ringPathSiteMean_le hℓ
      intro t
      exact (Real.abs_exp_sub_one_le (hεf₁ t)).trans
        ((mul_le_mul_of_nonneg_left (hεf t) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    rw [map_sub,ringPathSiteMean_one hℓ] at h
    exact h
  have hA₁ : 1/2 ≤ A := by
    have h := (abs_le.mp hA).1
    linarith only [h,hSmall]
  have hAp : 0 < A := (by norm_num : (0:ℝ) < 1/2).trans_le hA₁
  have hAeq : A = 1+ε*m+b := by
    unfold b R
    rw [map_sub,map_sub,map_smul,ringPathSiteMean_one hℓ,smul_eq_mul]
    change A = 1+ε*m+(A-1-ε*m)
    ring
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,ringBlockMassFluctuationReadout_apply,
    unitIntervalCenteredPath_apply,← hMean]
  change |(E t/A-1)/ε-(f t-m)| ≤ _
  have hExp : E t = 1+ε*f t+R t := by
    change E t = 1+ε*f t+(E t-1-ε*f t)
    ring
  have hEq : (E t/A-1)/ε-(f t-m) =
      ((R t-b)+ε*(1-A)*(f t-m))/(ε*A) := by
    field_simp [hε.ne',hAp.ne']
    rw [hExp]
    linear_combination -hAeq
  rw [hEq,abs_div,abs_of_pos (mul_pos hε hAp)]
  apply (div_le_iff₀ (mul_pos hε hAp)).mpr
  have h₁ : |R t-b| ≤ 2*(ε*M)^2 :=
    (abs_sub _ _).trans (by linarith only [hRE t,hb])
  have h₂ : |f t-m| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hf₀ t,hm])
  have h₃ : |ε*(1-A)*(f t-m)| ≤ 4*(ε*M)^2 := by
    rw [abs_mul,abs_mul,abs_of_pos hε,abs_sub_comm 1 A]
    calc
      _ ≤ ε*(2*ε*M)*(2*M) := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hA₁ (show 0 ≤ 12*ε^2*M^2 by positivity)]

theorem ringBlockMassFluctuationReadout_at_site (k : ℕ) {c : ℝ} (hc : 0 < c)
    (y : RingIncrements (k+1)) (j : Fin (k+1)) :
    ringBlockMassFluctuationReadout (k+1) c⁻¹ (ringIncrementPathReadout (k+1) c y)
      (quadraticRingSiteTime j) =
      c*(((k+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j-1) := by
  let x := (pinnedIncrementEquiv k).symm y
  let f := ringIncrementPathReadout (k+1) c y
  have hY : y.val = logMassIncrements (pinnedRealProfile x) := by
    rw [← pinnedIncrementEquiv_val,ContinuousLinearEquiv.apply_symm_apply]
  have hPinned (i : Fin (k+1)) : Real.exp (pinnedRealProfile x i) = pinnedProfileMass x i := by
    refine Fin.cases ?_ (fun b ↦ ?_) i
    · simp [pinnedRealProfile,pinnedProfileMass]
    · simp only [pinnedRealProfile_succ,pinnedProfileMass,Fin.cons_succ]
  have hExp (i : Fin (k+1)) :
      Real.exp (c⁻¹*f (quadraticRingSiteTime i)) = pinnedProfileMass x i := by
    rw [show f (quadraticRingSiteTime i) = c*∑ j ∈ prefixBonds i, y.val j from
      ringIncrementPathReadout_at_site c y i,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,hY,
      sum_prefixBonds_logMassIncrements,pinnedRealProfile_zero,sub_zero,hPinned]
  have hPos : 0 < ∑ i, pinnedProfileMass x i :=
    Finset.sum_pos (fun i _ ↦ pinnedProfileMass_pos x i) Finset.univ_nonempty
  have hℓ : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  rw [ringBlockMassFluctuationReadout_apply,ringPathSiteMean_apply]
  change (Real.exp (c⁻¹*f (quadraticRingSiteTime j))/
    ((∑ i, Real.exp (c⁻¹*f (quadraticRingSiteTime i)))/((k+1:ℕ):ℝ))-1)/c⁻¹ =
    c*(((k+1:ℕ):ℝ)*normalizedProfileBlockMass x j-1)
  simp_rw [hExp,normalizedProfileBlockMass]
  field_simp [hPos.ne',hℓ.ne',hc.ne']

end NHBandPoisson
