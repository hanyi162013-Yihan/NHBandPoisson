module

public import NHBandPoisson.GinibreClosedAngularNormalization
public import NHBandPoisson.GinibreFrameRelativePartition

/-! The Fourier determinants from the positive frame, angular volume,
and special determinant cancel in the retained correlation density. -/

@[expose] public noncomputable section

open Matrix Set

namespace NHBandPoisson

theorem re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant
    (l : ℕ) (q : ℝ) :
    (ginibreAngularHessianNonconstant l q).det.re=ginibreTangentFourierDeterminant l q := by
  rw [det_ginibreAngularHessianNonconstant,← Complex.ofReal_prod,Complex.ofReal_re]
  rfl

private theorem ginibre_retained_mul_error_le {a b A B h : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hh : 0≤h) (hh₁ : h≤1)
    (ha : |a-1|≤A*h) (hb : |b-1|≤B*h) :
    |a*b-1|≤(A+B+A*B)*h := by
  have hProd : |(a-1)*(b-1)|≤(A*h)*(B*h) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hA hh)
  have hSmall : (A*h)*(B*h)≤(A*B)*h := calc
    _ = (A*B)*(h*h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh hh₁) (mul_nonneg hA hB)
  rw [show a*b-1=((a-1)+(b-1))+(a-1)*(b-1) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
    (hProd.trans hSmall)).trans_eq ?_)
  ring

set_option maxHeartbeats 7400000 in
theorem exists_ginibreRetainedPrefactor_relative_error_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (η C : ℝ),0<η ∧ 0<C ∧ ∀ (l W : ℕ),3≤l+1 → W₀≤W →
      ∀ {q : ℝ},0≤q → q≤1-δ → (l+1:ℝ)/W≤η →
      let d := (k+1)*(k+1)
      let D := ginibreTangentFourierDeterminant l q
      let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
      let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
      let U := (ginibreFlatCompactNormalization (l+1) (k+1) (W-(k+1))).re
      let τ : ℝ := 3/(2*(W:ℝ)*(1-q))
      let t := (l+1:ℝ)*τ
      let β := ginibreAngularIncrementWeight q
      let j := ((1-β)^(l+1)-(-β)^(l+1))^d
      let H := ginibreUnitarySpectralHeatPeak (k+1) t/(j*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1))
      P≠⊤ ∧ 0<G ∧ 0<U ∧ |(P.toReal/G)*(H/U)*D^d-1|≤C*((l+1:ℝ)/W) := by
  obtain ⟨WF,ηF,hηF,CF,hCF,HF⟩ := exists_ginibrePositiveFramePartition_relative_error_le hδ hδ' k
  obtain ⟨T,CV,hT,hCV,HV⟩ := exists_ginibreAngularEndpointComparison (k+1)
  obtain ⟨ηU,CU,hηU,hCU,HU⟩ := exists_ginibreFlatCompactPrecisionComparison (k+1)
  let γ : ℝ := 3/(2*δ)
  have hγ : 0<γ := by unfold γ; positivity
  let η := min 1 (min ηF (min ηU (T/γ)))
  let CA := (CV*γ)+CU+(CV*γ)*CU
  have hCA : 0<CA := by unfold CA; positivity
  refine ⟨max WF (2*(k+1)+1),η,CF+CA+CF*CA,
    lt_min zero_lt_one (lt_min hηF (lt_min hηU (div_pos hT hγ))),by positivity,?_⟩
  intro l W hl hW q hq hBulk hh d D P G U τ t β j H
  have hW₂ : 2*(k+1)<W :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hW)
  have hW₀ : 0<W := by omega
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW₀
  have hq' : q<1 := by linarith only [hBulk,hδ]
  have hqδ : δ≤1-q := by linarith only [hBulk]
  let h := (l+1:ℝ)/W
  have hh₀ : 0≤h := by unfold h; positivity
  have hh₁ : h≤1 := hh.trans (min_le_left _ _)
  have ht : t≤γ*h := by
    have he : τ=(3/(2*(1-q)))/W := by unfold τ; rw [div_div]; ring
    have hb : (3:ℝ)/(2*(1-q))≤γ := by
      unfold γ
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hqδ])
    unfold t
    rw [he]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hW'.le) (by positivity)).trans_eq ?_
    unfold h
    ring
  have htT : t≤T := calc
    t ≤ γ*h := ht
    _ ≤ γ*(T/γ) := mul_le_mul_of_nonneg_left (hh.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hγ.le
    _ = _ := by field_simp
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  obtain ⟨hP,hF⟩ := HF l W hl ((le_max_left _ _).trans hW)
    (hh.trans ((min_le_right _ _).trans (min_le_left _ _))) hq hBulk
  let V := ginibreAngularGaussianVolume (k+1) l q W
  obtain ⟨hV,hH,hE⟩ := HV l q W hq hq' hW' htT
  let Y := ginibreFlatCompactGaussianPrefactor W (l+1) (k+1)
  obtain ⟨U₀,hU₀,hEqU,hDens⟩ := HU W l hW₂
    (hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUeq : U=U₀ := by unfold U; rw [hEqU,Complex.ofReal_re]
  have hG : 0<G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW₀
  have hD : 0<D := ginibreTangentFourierDeterminant_pos hq hδ hδ' hBulk _
  let f := (Real.sqrt D)⁻¹^d
  have hf : 0<f := by unfold f; positivity
  have hZ : Z.toReal=G*f := by
    have he := ginibreFrameTangentFreePartition_eq_fourierNormalization (k+1) l W hq hδ hδ' hBulk hW₀
    change Z=ENNReal.ofReal (G*f) at he
    rw [he,ENNReal.toReal_ofReal (mul_nonneg hG.le hf.le)]
  have hPower : D^(-((((k+1:ℕ):ℝ)^2)/2):ℝ)=f := by
    have he : (((k+1:ℕ):ℝ)^2)/2=(1/2:ℝ)*(d:ℝ) := by unfold d; push_cast; ring
    rw [he,Real.rpow_neg hD.le,Real.rpow_mul hD.le (1/2) (d:ℝ),
      Real.rpow_natCast,← Real.sqrt_eq_rpow,← inv_pow]
  have hVeq : V=Y*f := by
    unfold V Y ginibreAngularGaussianVolume ginibreFlatCompactGaussianPrefactor
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant,Nat.add_sub_cancel]
    dsimp only
    rw [hPower]
    ring
  have hY : 0<Y := by
    have hV₀ : 0<V := hV
    rw [hVeq] at hV₀
    exact pos_of_mul_pos_left hV₀ hf.le
  have hV₁ : 0<V := hV
  have hH₁ : |H/V-1|≤CV*γ*h := hE.trans
    ((mul_le_mul_of_nonneg_left ht hCV.le).trans_eq (by ring))
  have hU₁ : |(H/V)*(Y/U)-1|≤CA*h := by
    unfold CA
    rw [hUeq]
    exact ginibre_retained_mul_error_le (by positivity) hCU.le hh₀ hh₁ hH₁ hDens
  have hF₁ : |P.toReal/Z.toReal*(H/V*(Y/U))-1|≤(CF+CA+CF*CA)*h :=
    ginibre_retained_mul_error_le hCF.le hCA.le hh₀ hh₁ hF hU₁
  have hCancel : f*f*D^d=1 := by
    unfold f
    rw [← mul_pow,← mul_pow,← pow_two,inv_pow,Real.sq_sqrt hD.le,
      inv_mul_cancel₀ hD.ne',one_pow]
  have hRel : (P.toReal/G)*(H/U)*D^d=P.toReal/Z.toReal*(H/V*(Y/U)) := by
    have h1 : P.toReal/G=(P.toReal/Z.toReal)*f := by rw [hZ]; field_simp
    have h2 : H/U=(H/V*(Y/U))*f := by rw [hVeq]; field_simp
    rw [h1,h2,show (P.toReal/Z.toReal*f)*((H/V*(Y/U))*f)*D^d=
        P.toReal/Z.toReal*(H/V*(Y/U))*(f*f*D^d) by ring,hCancel,mul_one]
  rw [hRel]
  exact ⟨hP,hG,hUeq ▸ hU₀,hF₁⟩

end NHBandPoisson
