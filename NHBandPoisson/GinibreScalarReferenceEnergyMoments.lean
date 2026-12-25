module

public import NHBandPoisson.GinibreFrameEnergyMoments
public import NHBandPoisson.GinibreReconstructedAngularEnergy
public import NHBandPoisson.GinibreWishartOperatorEnergy
public import NHBandPoisson.GinibreWeightedScalarReferenceEnergy

/-! The actual frame, translated Wishart, and heat-bridge energies have
uniform moments on their retained reference law after angular reweighting. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem exists_lintegral_ginibreScalarReferenceEnergy_moments
    {δ A D a₀ b₀ B : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hA : 0≤A) (hD : 0<D) (ha₀ : 0<a₀) (hb₀ : 0≤b₀) (hB : 0≤B) (k p : ℕ) :
    ∃ W₀ : ℕ, ∃ ε₀ η K₁ K₂ : ℝ, 0<ε₀ ∧ 0<η ∧ 0<K₁ ∧ 0<K₂ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W → ∀ {q ε τ d : ℝ},
        0≤q → q≤1-δ → 0<ε → ε≤ε₀ → 0<τ → (l+1:ℝ)/W≤η →
        (l+1:ℝ)*τ≤a₀*((l+1:ℝ)/W) → 0≤d → d≤b₀*((l+1:ℝ)/W) →
        let X := GinibreHermitianComponent (k+1) → RingIncrements (l+1)
        let Y := Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ
        let Z := Fin (l+1) → ComplexUnitary (Fin (k+1))
        let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
        let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
        let ω := ginibreSpectralHeatBridge (k+1) τ l
        ∀ H : Z → ℝ, Measurable H → (∀ z, 0≤H z ∧ H z≤D*ginibreTotalStepEnergy z) →
        ∀ w : Z → ℝ≥0∞, Measurable w → (∫⁻ z, (w z)^2 ∂ω)≤ENNReal.ofReal B →
        let m := μ.prod (ν.prod (ω.withDensity w))
        let E (x : X×Y×Z) := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x.1)+
          ginibreWishartFieldClippedOperatorEnergy x.2.1+H x.2.2+d
        (∫⁻ x, ENNReal.ofReal ((E x)^(p+1)) ∂m)≤ENNReal.ofReal (K₁*((l+1:ℝ)/W)^(p+1)) ∧
        (∫⁻ x, ENNReal.ofReal (Real.exp (A*E x)) ∂m)≤ENNReal.ofReal K₂ := by
  let j := 2*(p+1)
  let Dk := ((k+1:ℕ):ℝ)^2
  obtain ⟨W₁,t₁,ε₁,C₁,ht₁,hε₁,hC₁,hF₁⟩ :=
    exists_lintegral_ginibreFrameRetained_energy_pow_le hδ hδ' k (2*p+1)
  obtain ⟨W₂,t₂,ε₂,C₂,ht₂,hε₂,hC₂,hF₂⟩ :=
    exists_lintegral_ginibreFrameRetained_energy_exp_le hδ hδ' k (show 0≤2*A by positivity)
  obtain ⟨W₃,t₃,ht₃,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨C₃,hC₃,hS₁⟩ := exists_lintegral_pow_ginibreWishartOperatorEnergy_le (k:=k+1) (by omega) j
  obtain ⟨C₄,hC₄,hS₂⟩ := exists_lintegral_exp_ginibreWishartOperatorEnergy_le (k:=k+1) (by omega)
  obtain ⟨T,c,C₅,hT,hc,hC₅,hU⟩ :=
    exists_ginibreSpectralHeatBridge_dominatedEnergy_moments (k+1) (by omega) hD (show 0≤2*A by positivity)
  let W₄ := ⌈128*(2*A)*Dk⌉₊
  let η := min 1 (min t₁ (min t₂ (min t₃ (T/a₀))))
  let N := C₁+C₃+(j.factorial:ℝ)*c^j*C₅*a₀^j+b₀^j
  let K₁ := 1+Real.sqrt B*Real.sqrt (((2:ℝ)^j)^2*N)
  let K₂ := 1+Real.sqrt B*Real.sqrt (C₂*(Real.exp (C₄*(2*A))*(C₅*Real.exp ((2*A)*b₀))))
  have hη : 0<η := lt_min zero_lt_one (lt_min ht₁ (lt_min ht₂ (lt_min ht₃ (div_pos hT ha₀))))
  have hN : 0≤N := by unfold N; positivity
  refine ⟨max (max W₁ W₂) (max W₃ W₄),min ε₁ ε₂,η,K₁,K₂,lt_min hε₁ hε₂,hη,
    by unfold K₁; positivity,by unfold K₂; positivity,?_⟩
  intro l W hL hW₀ hW q ε τ d hq hBulk hε hCut hτ hh hτh hd hd' X Y Z μ ν ω H hH hH₀ w hw hw₂ m E
  let s := (l+1:ℝ)/W
  let F (x : X) := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let G (y : Y) := ginibreWishartFieldClippedOperatorEnergy y
  have hs : 0≤s := by unfold s; positivity
  have hs₁ : s≤1 := hh.trans (min_le_left _ _)
  have hs₂ : s≤t₁ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₃ : s≤t₂ := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs₄ : s≤t₃ := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hs₅ : s≤T/a₀ := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hτT : (l+1:ℝ)*τ≤T := hτh.trans (by rw [mul_comm]; exact (le_div_iff₀ ha₀).mp hs₅)
  have hW₁ : W₁≤W := ((le_max_left _ _).trans (le_max_left _ _)).trans hW₀
  have hW₂ : W₂≤W := ((le_max_right _ _).trans (le_max_left _ _)).trans hW₀
  have hW₃ : W₃≤W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW₀
  have hW₄ : W₄≤W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW₀
  have hSTilt : (2*A)*Dk≤(W:ℝ)/128 := by
    apply (le_div_iff₀ (show 0<(128:ℝ) by norm_num)).mpr
    have h := (Nat.le_ceil (128*(2*A)*Dk)).trans (show (W₄:ℝ)≤W by exact_mod_cast hW₄)
    linarith only [h]
  have hF : Measurable F := measurable_ginibreFrameFieldEnergy.comp measurable_ginibreFrameClosedTangentField
  have hG : Measurable G := measurable_ginibreWishartFieldClippedOperatorEnergy
  have hF₀ (x : X) : 0≤F x := ginibreFrameFieldEnergy_nonneg _
  have hG₀ (y : Y) : 0≤G y := ginibreWishartFieldClippedOperatorEnergy_nonneg _
  obtain ⟨hμ₁,hμ₂⟩ := hMass hL hW₃ hW hs₄ hq hBulk
  let _ : IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W q) :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
      (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hμ₁)) hμ₂
  let _ (i : Fin (l+1)) : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hμ : μ Set.univ≤1 := by change (Measure.restrict _ _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hpF : (∫⁻ x, ENNReal.ofReal ((F x)^j) ∂μ)≤ENNReal.ofReal (C₁*s^j) := by
    have h := hF₁ hL hW₁ hW hs₂ hq hBulk hε (hCut.trans (min_le_left _ _))
    rw [show 2*p+1+1=j by unfold j; omega] at h
    exact h
  have hpG : (∫⁻ y, ENNReal.ofReal ((G y)^j) ∂ν)≤ENNReal.ofReal (C₃*s^j) := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using (hS₁ (J:=Fin (l+1)) hW)
  obtain ⟨heH,hpH⟩ := hU τ hτ l (by omega) hτT H hH₀
  have hpH' : (∫⁻ z, ENNReal.ofReal ((H z)^j) ∂ω)≤ENNReal.ofReal ((j.factorial:ℝ)*c^j*C₅*a₀^j*s^j) := by
    refine (hpH j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc ((j.factorial:ℝ)*c^j*C₅) _ _, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hτh j) (by positivity)
  have hpd : ENNReal.ofReal (d^j)≤ENNReal.ofReal (b₀^j*s^j) := by
    rw [← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hd hd' j)
  have heF : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*A)*F x)) ∂μ)≤ENNReal.ofReal C₂ :=
    hF₂ hL hW₂ hW hs₃ hq hBulk hε (hCut.trans (min_le_right _ _))
  have heG : (∫⁻ y, ENNReal.ofReal (Real.exp ((2*A)*G y)) ∂ν)≤ENNReal.ofReal (Real.exp (C₄*(2*A))) := by
    have h := hS₂ (J:=Fin (l+1)) hW (show 0≤2*A by positivity) hSTilt
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hs₁)))
  have hed : ENNReal.ofReal (Real.exp ((2*A)*d))≤ENNReal.ofReal (Real.exp ((2*A)*b₀)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hd'.trans (mul_le_of_le_one_right hb₀ hs₁)) (by positivity)))
  have hPower := lintegral_pow_ginibreWeightedScalarEnergy_le μ ν ω hμ (by simp [ν]) (by simp)
    w hw F G H hF hG hH hF₀ hG₀ (fun z ↦ (hH₀ z).1) hd (p+1)
  have hExp := lintegral_exp_ginibreWeightedScalarEnergy_le μ ν ω hμ (by simp [ν]) w hw F G H hF hG hH A d
  constructor
  · refine hPower.trans ?_
    change _≤ENNReal.ofReal (K₁*s^(p+1))
    have hTot : (∫⁻ x, ENNReal.ofReal ((F x)^j) ∂μ)+(∫⁻ y, ENNReal.ofReal ((G y)^j) ∂ν)+
        (∫⁻ z, ENNReal.ofReal ((H z)^j) ∂ω)+ENNReal.ofReal (d^j)≤ENNReal.ofReal (N*s^j) := by
      refine (add_le_add (add_le_add (add_le_add hpF hpG) hpH') hpd).trans_eq ?_
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold N
      ring
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hw₂ (by norm_num))
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hTot) (by norm_num))).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hB (by norm_num),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    simp only [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (by positivity : 0≤((2:ℝ)^j)^2),Real.sqrt_mul hN]
    have hsPow : Real.sqrt (s^j)=s^(p+1) := by
      rw [show j=(p+1)*2 by unfold j; omega,pow_mul,Real.sqrt_sq (pow_nonneg hs _)]
    rw [hsPow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold K₁
    rw [Real.sqrt_mul (by positivity : 0≤((2:ℝ)^j)^2)]
    nlinarith only [pow_nonneg hs (p+1)]
  · refine hExp.trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hw₂ (by norm_num)) (ENNReal.rpow_le_rpow
      (mul_le_mul' heF (mul_le_mul' heG (mul_le_mul' heH hed))) (by norm_num))).trans ?_
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_rpow_of_nonneg hB (by norm_num),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    simp only [← Real.sqrt_eq_rpow]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold K₂
    linarith

end NHBandPoisson
