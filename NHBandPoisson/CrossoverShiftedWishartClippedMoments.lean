module

public import NHBandPoisson.CrossoverWishartClippedRadialMoments
public import NHBandPoisson.CrossoverRareDefectProduct

/-! The clipped Wishart trace and energy retain their moment bounds
under the small common translation used for spatial sources. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 5900000 in
theorem exists_lintegral_exp_ginibreShiftedWishartClippedTrace_le (k : ℕ) (hk : 0 < k)
    {r : ℝ} (hr : 0 < r) :
    ∃ K ≥ 0, ∀ {l W : ℕ}, k ≤ W → ∀ {a : ℝ}, |a| ≤ (W:ℝ)/2 →
    ∀ (Δ : M[k]), ‖Δ‖ ≤ r/2 →
      (∫⁻ S : J[l] → M[k], ENNReal.ofReal (Real.exp
        (a*ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)))
        ∂Measure.pi (fun _ : J[l] => (ginibreScaledWishartLaw (W:ℝ) W k).map (fun R => R-Δ))) ≤
      ENNReal.ofReal (Real.exp ((l+1:ℝ)*|a*Δ.trace.re| + (2*(k:ℝ)*a^2+K)*((l+1:ℝ)/W))) := by
  obtain ⟨C,c,hC,hc,H⟩ := exists_crossoverWishartRadius_far_power_bound (k := k) hk 0 (half_pos hr)
  refine ⟨C/c,(div_pos hC hc).le,?_⟩
  intro l W hW a ha Δ hΔ
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let shift (R : M[k]) := R-Δ
  let ν := μ.map shift
  let T := {R : M[k] | r < ‖R-1‖}
  let f (R : M[k]) := ginibreWishartCenteredTrace (if R ∈ T then 1 else R)
  let g (R : M[k]) := ENNReal.ofReal (Real.exp (a*f R))
  let P (R : M[k]) := ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  have hs : Measurable shift := (continuous_id.sub continuous_const).measurable
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr hμ
  have hT : MeasurableSet T := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  have hg : Measurable g := (((measurable_ginibreWishartCenteredTrace.comp
    (measurable_const.ite hT measurable_id)).const_mul a).exp).ennreal_ofReal
  have hP : Measurable P := (measurable_ginibreWishartCenteredTrace.const_mul a).exp.ennreal_ofReal
  have hOne : ginibreWishartCenteredTrace (1:M[k]) = 0 := by
    simp [ginibreWishartCenteredTrace,Matrix.trace_one]
  have hFar : ν T ≤ ENNReal.ofReal (C*Real.exp (-c*(W:ℝ))) := by
    rw [show ν = μ.map shift from rfl, Measure.map_apply hs hT]
    refine (measure_mono (t := {R : M[k] | r/2 < ‖R-1‖}) ?_).trans ?_
    · intro R hR
      change r < ‖R - Δ - 1‖ at hR
      have he : R-Δ-1 = R-1-Δ := by abel
      rw [he] at hR
      have hNorm := (norm_sub_le (R-1) Δ).trans (add_le_add_right hΔ _)
      exact lt_of_add_lt_add_right (by linarith only [hNorm,hR] : r/2 + r/2 < ‖R-1‖ + r/2)
    · simpa only [pow_zero,ENNReal.ofReal_one,lintegral_const,one_mul,Measure.restrict_apply_univ] using
        H W hW (by omega)
  have hWpos : 0 < (W:ℝ) := by exact_mod_cast (hk.trans_le hW)
  have hSmall : C*Real.exp (-c*(W:ℝ)) ≤ (C/c)/W := by
    have hv : 0 < c*(W:ℝ) := mul_pos hc hWpos
    have he : Real.exp (-c*(W:ℝ)) ≤ (c*(W:ℝ))⁻¹ := by
      rw [show -c*(W:ℝ) = -(c*(W:ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ hv (by linarith [Real.add_one_le_exp (c*(W:ℝ))])
    exact (mul_le_mul_of_nonneg_left he hC.le).trans_eq (by rw [mul_inv]; ring)
  let u := |a*Δ.trace.re|+2*(k:ℝ)*a^2/W
  let v := (C/c)/W
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hSite : (∫⁻ R, g R ∂ν) ≤ ENNReal.ofReal (Real.exp (u+v)) := by
    have hG (R : M[k]) : g (shift R) ≤ ENNReal.ofReal (Real.exp |a*Δ.trace.re|)*P R +
        (shift ⁻¹' T).indicator (fun _ => (1:ℝ≥0∞)) R := by
      by_cases hR : shift R ∈ T
      · have hR' : R ∈ shift ⁻¹' T := hR
        simp only [g,f,ite_eq_left hR,hOne,mul_zero,Real.exp_zero,ENNReal.ofReal_one,indicator_of_mem hR']
        exact le_add_self
      · have hR' : R ∉ shift ⁻¹' T := hR
        simp only [g,f,ite_eq_right hR, indicator_of_notMem hR',add_zero,P]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hTrace : ginibreWishartCenteredTrace (shift R) = ginibreWishartCenteredTrace R-Δ.trace.re := by
          simp only [ginibreWishartCenteredTrace,shift,Matrix.trace_sub,Complex.sub_re]
          ring
        rw [hTrace,mul_sub]
        linarith only [neg_le_abs (a*Δ.trace.re)]
    rw [lintegral_map hg hs]
    refine (lintegral_mono hG).trans ?_
    rw [lintegral_add_left (hP.const_mul _), lintegral_const_mul _ hP,
      lintegral_indicator_const (hs hT), one_mul, ← Measure.map_apply hs hT]
    have hMoment := lintegral_exp_ginibreWishartCenteredTrace_le hk (hk.trans_le hW) ha
    refine (add_le_add (mul_le_mul' le_rfl hMoment) (hFar.trans (ENNReal.ofReal_le_ofReal hSmall))).trans ?_
    change ENNReal.ofReal (Real.exp |a*Δ.trace.re|)*ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2/W)) +
      ENNReal.ofReal v ≤ _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_add (Real.exp_nonneg _) hv]
    apply ENNReal.ofReal_le_ofReal
    change Real.exp u + v ≤ Real.exp (u+v)
    calc
      _ ≤ Real.exp u*(1+v) := by
        rw [mul_add,mul_one]
        exact add_le_add le_rfl (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.one_le_exp hu) hv)
      _ ≤ Real.exp u*Real.exp v :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp v) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  change (∫⁻ S : J[l] → M[k], ENNReal.ofReal (Real.exp
    (a*∑ i, f (S i))) ∂Measure.pi (fun _ => ν)) ≤ _
  simp_rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  change (∫⁻ S : J[l] → M[k], ∏ i, g (S i) ∂Measure.pi (fun _ => ν)) ≤ _
  rw [lintegral_pi_product_of_measurable ν (fun _ => g) (fun _ => hg),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (pow_le_pow_left' hSite _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  congr 2
  unfold u v
  ring

theorem ginibreWishartFieldClippedOperatorEnergy_shift_le {k l : ℕ}
    (R : J[l] → M[k]) (Δ : M[k]) :
    ginibreWishartFieldClippedOperatorEnergy (fun i => R i-Δ) ≤
      2*ginibreWishartFieldClippedOperatorEnergy R + 2*(l+1:ℝ)*‖Δ‖^2 := by
  unfold ginibreWishartFieldClippedOperatorEnergy
  rw [Finset.mul_sum, show 2*(l+1:ℝ)*‖Δ‖^2 = ∑ _ : J[l], 2*‖Δ‖^2 by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ‖R i-1‖ ≤ 1
  · rw [min_eq_right (pow_le_one₀ (norm_nonneg _) hi)]
    refine (min_le_right _ _).trans ?_
    have hNorm : ‖R i-Δ-1‖ ≤ ‖R i-1‖+‖Δ‖ := by
      rw [show R i-Δ-1 = R i-1-Δ by abel]
      exact norm_sub_le _ _
    have hs := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    nlinarith only [hs, sq_nonneg (‖R i-1‖-‖Δ‖)]
  · rw [min_eq_left (one_le_pow₀ (le_of_lt (not_le.mp hi)))]
    exact (min_le_left _ _).trans (by nlinarith only [sq_nonneg ‖Δ‖])

def crossoverShiftedWishartRadialEnergyWeight {k l : ℕ} (r A B : ℝ) (R : J[l] → M[k]) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| +
      B*ginibreWishartFieldClippedOperatorEnergy R))

theorem measurable_crossoverShiftedWishartRadialEnergyWeight {k l : ℕ} (r A B : ℝ) :
    Measurable (crossoverShiftedWishartRadialEnergyWeight (k := k) (l := l) r A B) := by
  let h := measurable_crossoverWishartRadiusClip (k := k) (l := l) r
  have hT : Measurable (fun R : J[l] → M[k] =>
      |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|) :=
    continuous_abs.measurable.comp (measurable_ginibreWishartFieldCenteredTrace.comp h)
  exact ((hT.const_mul A).add
    (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul B)).exp.ennreal_ofReal

set_option maxHeartbeats 6700000 in
theorem exists_lintegral_crossoverShiftedWishartRadialEnergyWeight_le (k : ℕ) (hk : 0 < k)
    {r A B H S : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ W₀ : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {l W : ℕ}, W₀ ≤ W →
    (l+1:ℝ)/W ≤ H → ∀ (Δ : M[k]), ‖Δ‖ ≤ r/2 →
    (l+1:ℝ)*|Δ.trace.re| ≤ S → (l+1:ℝ)*‖Δ‖^2 ≤ S →
    (∫⁻ R : J[l] → M[k], crossoverShiftedWishartRadialEnergyWeight r A B R
      ∂Measure.pi (fun _ : J[l] => (ginibreScaledWishartLaw (W:ℝ) W k).map (fun R => R-Δ))) ≤ C := by
  obtain ⟨K,hK,HK⟩ := exists_lintegral_exp_ginibreShiftedWishartClippedTrace_le k hk hr
  obtain ⟨Q,hQ,HQ⟩ := exists_lintegral_exp_ginibreWishartOperatorEnergy_le hk
  let wA := ⌈4*A⌉₊
  let wB := ⌈512*B*(k:ℝ)^2⌉₊
  let U := ENNReal.ofReal (Real.exp (2*A*S+(2*(k:ℝ)*(2*A)^2+K)*H))
  let V := ENNReal.ofReal (Real.exp (4*B*S+Q*(4*B)*H))
  refine ⟨max k (max wA wB), U+(U+V), ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩⟩,?_⟩
  intro l W hW hAspect Δ hΔ hTrace hEnergy
  have hkW := (le_max_left k (max wA wB)).trans hW
  have hA' : |2*A| ≤ (W:ℝ)/2 := by
    rw [abs_of_nonneg (by positivity)]
    have h := (Nat.le_ceil (4*A)).trans
      (show (wA:ℝ) ≤ W by exact_mod_cast ((le_max_left wA wB).trans (le_max_right k _)).trans hW)
    linarith
  have hB' : (4*B)*(k:ℝ)^2 ≤ (W:ℝ)/128 := by
    have h := (Nat.le_ceil (512*B*(k:ℝ)^2)).trans
      (show (wB:ℝ) ≤ W by exact_mod_cast ((le_max_right wA wB).trans (le_max_right k _)).trans hW)
    linarith
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let shift (R : M[k]) := R-Δ
  let ν := μ.map shift
  let P := Measure.pi (fun _ : J[l] => ν)
  let T (R : J[l] → M[k]) := ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)
  let E (R : J[l] → M[k]) := ginibreWishartFieldClippedOperatorEnergy R
  let f (b : ℝ) (R : J[l] → M[k]) := ENNReal.ofReal (Real.exp (b*T R))
  let g (R : J[l] → M[k]) := ENNReal.ofReal (Real.exp ((2*B)*E R))
  have hf (b : ℝ) : Measurable (f b) :=
    ((measurable_ginibreWishartFieldCenteredTrace.comp (measurable_crossoverWishartRadiusClip r)).const_mul _).exp.ennreal_ofReal
  have hg : Measurable g :=
    (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul _).exp.ennreal_ofReal
  have hTrace' : (l+1:ℝ)*|(2*A)*Δ.trace.re| ≤ 2*A*S := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*A),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hTrace (by positivity)
  have h₁ : (∫⁻ R, f (2*A) R ∂P) ≤ U := by
    refine (HK hkW hA' Δ hΔ).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (add_le_add hTrace' (mul_le_mul_of_nonneg_left hAspect (by positivity))))
  have h₂ : (∫⁻ R, f (-(2*A)) R ∂P) ≤ U := by
    refine (HK hkW (by rwa [abs_neg]) Δ hΔ).trans ?_
    rw [neg_mul,abs_neg,neg_sq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (add_le_add hTrace' (mul_le_mul_of_nonneg_left hAspect (by positivity))))
  have hs : Measurable shift := (continuous_id.sub continuous_const).measurable
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let _ : ∀ _ : J[l], SigmaFinite ν := fun _ => inferInstance
  have hMap : MeasurePreserving (fun R : J[l] → M[k] => fun i => shift (R i))
      (Measure.pi (fun _ : J[l] => μ)) P :=
    measurePreserving_pi _ _ fun _ => ⟨hs,rfl⟩
  have h₃ : (∫⁻ R, g R ∂P) ≤ V := by
    let b := ENNReal.ofReal (Real.exp (4*B*S))
    let g₀ (R : J[l] → M[k]) := ENNReal.ofReal (Real.exp ((4*B)*ginibreWishartFieldClippedOperatorEnergy R))
    rw [← hMap.lintegral_comp hg]
    have hb := HQ (J := J[l]) (hk.trans_le hkW) (show 0 ≤ 4*B by positivity) hB'
    have hBd := hb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (show (Fintype.card J[l]:ℝ)/W ≤ H by
        simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hAspect) (by positivity))))
    calc
      _ ≤ ∫⁻ R : J[l] → M[k], b*g₀ R ∂Measure.pi (fun _ : J[l] => μ) := by
        apply lintegral_mono
        intro R
        change ENNReal.ofReal (Real.exp ((2*B)*E (fun i => shift (R i)))) ≤
          ENNReal.ofReal (Real.exp (4*B*S)) *
            ENNReal.ofReal (Real.exp ((4*B)*ginibreWishartFieldClippedOperatorEnergy R))
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hM := mul_le_mul_of_nonneg_left (ginibreWishartFieldClippedOperatorEnergy_shift_le R Δ)
          (show 0 ≤ 2*B by positivity)
        have hD := mul_le_mul_of_nonneg_left hEnergy (show 0 ≤ 4*B by positivity)
        change (2*B)*ginibreWishartFieldClippedOperatorEnergy (fun i => R i-Δ) ≤
          4*B*S+4*B*ginibreWishartFieldClippedOperatorEnergy R
        nlinarith only [hM,hD]
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl hBd).trans_eq ?_
        unfold V
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hPoint (R : J[l] → M[k]) :
      crossoverShiftedWishartRadialEnergyWeight r A B R ≤ f (2*A) R+(f (-(2*A)) R+g R) := by
    rcases le_total (A*|T R|) (B*E R) with h|h
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h] :
        A*|T R|+B*E R ≤ (2*B)*E R))).trans (le_add_self.trans le_add_self)
    · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h] :
        A*|T R|+B*E R ≤ (2*A)*|T R|))).trans ?_
      by_cases hT : 0 ≤ T R
      · rw [abs_of_nonneg hT]
        exact le_self_add
      · rw [abs_of_nonpos (not_le.mp hT).le,mul_neg,← neg_mul]
        exact le_self_add.trans le_add_self
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left (hf _),lintegral_add_left (hf _)]
  exact add_le_add h₁ (add_le_add h₂ h₃)

end NHBandPoisson
