module

public import NHBandPoisson.IntegratedTailQuarticExpansion
public import NHBandPoisson.ShiftedTailMatchingCubicMoments

/-! Averaging the integrated fifth-power remainder over an independent
centered shift leaves only its second, third and fourth moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem integrable_and_integral_abs_shifted_tail_sub_quartic_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Measure ℝ} [IsProbabilityMeasure A] {g D H J : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hJC : Continuous J) (hJL : IntegrableTranslationBound J L)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₄ : Integrable (fun ω ↦ (Y ω)^4) μ)
    (hY₅ : Integrable (fun ω ↦ |Y ω|^5) μ)
    {V C W : ℝ} (hMean : (∫ ω, Y ω ∂μ) = 0)
    (hVar : (∫ ω, (Y ω)^2 ∂μ) = V) (hCub : (∫ ω, (Y ω)^3 ∂μ) = C)
    (hFour : (∫ ω, (Y ω)^4 ∂μ) = W) :
    let R (t : ℝ) := (∫ ω, A.real (Ioi (t-Y ω)) ∂μ)-
      (A.real (Ioi t)-V*D t/2+C*H t/6-W*J t/24)
    Integrable R ∧ (∫ t, |R t|) ≤ L*(∫ ω, |Y ω|^5 ∂μ) := by
  intro R
  let T (t : ℝ) := A.real (Ioi t)
  let E (p : Ω × ℝ) := T (p.2-Y p.1)-T p.2-Y p.1*g p.2+
    (Y p.1)^2*D p.2/2-(Y p.1)^3*H p.2/6+(Y p.1)^4*J p.2/24
  have hT : Measurable T := (show Antitone T from fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).measurable
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hDC : Continuous D := continuous_iff_continuousAt.mpr fun t ↦ (hH t).continuousAt
  have hHC : Continuous H := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have hM : Measurable E := by
    have hg := hgC.measurable
    have hD := hDC.measurable
    have hH := hHC.measurable
    have hJ := hJC.measurable
    unfold E
    fun_prop
  have hSlice (ω : Ω) : Integrable (fun t ↦ E (ω,t)) ∧ (∫ t, |E (ω,t)|) ≤ L*|Y ω|^5 :=
    integrable_and_integral_abs_tail_quartic_remainder_le hL hD hH hJ hJC hJL hTail (Y ω)
  have hProd : Integrable E (μ.prod volume) := by
    refine (integrable_prod_iff hM.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun ω ↦ (hSlice ω).1,?_⟩
    have hm := hM.norm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    refine (hY₅.const_mul L).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hn : 0 ≤ (∫ t, ‖E (ω,t)‖) := integral_nonneg fun _ ↦ norm_nonneg _
    change ‖∫ t, ‖E (ω,t)‖‖ ≤ _
    rw [Real.norm_of_nonneg hn]
    simpa only [Real.norm_eq_abs] using (hSlice ω).2
  have hEq (t : ℝ) : (∫ ω, E (ω,t) ∂μ) = R t := by
    let B (ω : Ω) := T (t-Y ω)
    let I (ω : Ω) := Y ω*g t
    let I₂ (ω : Ω) := (Y ω)^2*(D t/2)
    let I₃ (ω : Ω) := (Y ω)^3*(H t/6)
    let I₄ (ω : Ω) := (Y ω)^4*(J t/24)
    have hB : Integrable B μ := by
      refine Integrable.of_bound (hT.comp (measurable_const.sub hY)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ B ω from ENNReal.toReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hp : Integrable (fun _ : Ω ↦ T t) μ := integrable_const _
    have hY₁ : Integrable Y μ := by
      simpa only [pow_one] using integrable_pow_le_four hY hY₄ (k:=1) (by decide)
    have hI : Integrable I μ := hY₁.mul_const _
    have hI₂ : Integrable I₂ μ := (integrable_pow_le_four hY hY₄ (k:=2) (by decide)).mul_const _
    have hI₃ : Integrable I₃ μ := (integrable_pow_le_four hY hY₄ (k:=3) (by decide)).mul_const _
    have hI₄ : Integrable I₄ μ := hY₄.mul_const _
    have he (ω : Ω) : E (ω,t) = B ω-T t-I ω+I₂ ω-I₃ ω+I₄ ω := by unfold E B I I₂ I₃ I₄; ring
    simp_rw [he]
    have h₁ := integral_sub (hB.sub hp) hI
    have h₂ := integral_add ((hB.sub hp).sub hI) hI₂
    have h₃ := integral_sub (((hB.sub hp).sub hI).add hI₂) hI₃
    have h₄ := integral_add ((((hB.sub hp).sub hI).add hI₂).sub hI₃) hI₄
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃ h₄
    rw [h₄,h₃,h₂,h₁,integral_sub hB hp,integral_const,probReal_univ,one_smul]
    unfold I I₂ I₃ I₄
    rw [integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const,hMean,hVar,hCub,hFour]
    unfold R B
    ring
  refine ⟨hProd.integral_prod_right.congr (ae_of_all _ hEq),?_⟩
  simp_rw [← hEq]
  calc
    _ ≤ ∫ t, ∫ ω, |E (ω,t)| ∂μ :=
      integral_mono hProd.integral_prod_right.abs hProd.abs.integral_prod_right
        (fun _ ↦ abs_integral_le_integral_abs)
    _ = ∫ ω, (∫ t, |E (ω,t)|) ∂μ :=
      (integral_integral_swap (f := fun ω t ↦ |E (ω,t)|) hProd.abs).symm
    _ ≤ ∫ ω, L*|Y ω|^5 ∂μ :=
      integral_mono hProd.abs.integral_prod_left (hY₅.const_mul L) fun ω ↦ (hSlice ω).2
    _ = _ := integral_const_mul _ _

end NHBandPoisson
