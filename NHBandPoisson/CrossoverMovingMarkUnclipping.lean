module

public import NHBandPoisson.CrossoverMovingMarkProduct
public import NHBandPoisson.CrossoverBulkClippedLimitTransfer

/-! The angular and positive clips can be removed simultaneously
from a moving marked integral using product fourth moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem norm_mul_sub_crossoverClippedPair_le (u p : ℂ) {r : ℝ} (hr : 0<r) :
    ‖u*p-crossoverComplexClip r hr u*crossoverComplexClip r hr p‖≤
      (2/r)*(max 1 ‖u‖*max 1 ‖p‖)^2 := by
  let U := max 1 ‖u‖
  let P := max 1 ‖p‖
  have hU : 1≤U := le_max_left _ _
  have hP : 1≤P := le_max_left _ _
  have hU₀ := zero_le_one.trans hU
  have hP₀ := zero_le_one.trans hP
  rw [show u*p-crossoverComplexClip r hr u*crossoverComplexClip r hr p =
    (u-crossoverComplexClip r hr u)*p+crossoverComplexClip r hr u*(p-crossoverComplexClip r hr p) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hUp : ‖u-crossoverComplexClip r hr u‖≤U^2/r :=
    (norm_sub_crossoverComplexClip_le hr u).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) hr.le)
  have hPp : ‖p-crossoverComplexClip r hr p‖≤P^2/r :=
    (norm_sub_crossoverComplexClip_le hr p).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) hr.le)
  calc
    _ ≤ U^2/r*P+U*(P^2/r) :=
      add_le_add (mul_le_mul hUp (le_max_right _ _) (norm_nonneg _) (by positivity))
        (mul_le_mul ((norm_crossoverComplexClip_le hr u).trans (le_max_right _ _)) hPp (norm_nonneg _) hU₀)
    _ ≤ U^2/r*P^2+U^2*(P^2/r) := by
      have h₁ : U≤U^2 := by rw [pow_two]; exact le_mul_of_one_le_left hU₀ hU
      have h₂ : P≤P^2 := by rw [pow_two]; exact le_mul_of_one_le_left hP₀ hP
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
    _ = _ := by ring

theorem integrable_and_integral_norm_le_of_crossoverSourceMoments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F A : Ω→ℂ) (D : Ω→ℝ) (hF : Measurable F) (hA : Measurable A) (hD : Measurable D)
    {C : ℝ} (hC : 0≤C)
    (hBound : ∀ᵐ x ∂μ,1≤D x ∧ ‖F x‖≤C*(‖A x‖*D x))
    {K M : ℝ≥0∞} (hK : K≠⊤) (hM : M≠⊤)
    (hSq : (∫⁻ x,‖A x‖ₑ^2 ∂μ)≤K) (hFourth : (∫⁻ x,ENNReal.ofReal (D x)^4 ∂μ)≤M) :
    Integrable F μ ∧ (∫ x,‖F x‖ ∂μ)≤(ENNReal.ofReal C*(K^(1/2:ℝ)*M^(1/2:ℝ))).toReal := by
  let J := ENNReal.ofReal C*(K^(1/2:ℝ)*M^(1/2:ℝ))
  have hJ : J≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM))
  have hD₂ : (∫⁻ x,(ENNReal.ofReal (D x)^2)^2 ∂μ)≤M := by
    simpa only [← pow_mul] using hFourth
  have hMix := lintegral_mul_le_of_square_bounds μ hA.enorm (hD.ennreal_ofReal.pow_const 2) hSq hD₂
  have hMajor : ∀ᵐ x ∂μ,‖F x‖ₑ≤ENNReal.ofReal C*(‖A x‖ₑ*(ENNReal.ofReal (D x))^2) := by
    filter_upwards [hBound] with x hx
    have hd : 0≤D x := zero_le_one.trans hx.1
    have hp : D x≤D x^2 := by rw [pow_two]; exact le_mul_of_one_le_left hd hx.1
    have h := hx.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hC)
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow hd,← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h
  have hL : (∫⁻ x,‖F x‖ₑ ∂μ)≤J := by
    refine (lintegral_mono_ae hMajor).trans ?_
    have hEq := lintegral_const_mul (μ:=μ) (ENNReal.ofReal C)
      (show Measurable (fun x ↦ ‖A x‖ₑ * ENNReal.ofReal (D x)^2) from
        hA.enorm.mul (hD.ennreal_ofReal.pow_const 2))
    exact hEq.trans_le (mul_le_mul' le_rfl hMix)
  refine ⟨⟨hF.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr (hL.trans_lt hJ.lt_top)⟩,?_⟩
  rw [integral_norm_eq_lintegral_enorm hF.aestronglyMeasurable]
  exact ENNReal.toReal_mono hJ hL

set_option maxHeartbeats 5500000 in
theorem eventually_integrable_and_tendsto_integral_crossoverUnclippedMark_sub
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (A B B₀ U U₀ P P₀ : ∀ n,Ω n→ℂ)
    (hA : ∀ n,Measurable (A n)) (hB : ∀ n,Measurable (B n)) (hB₀ : ∀ n,Measurable (B₀ n))
    (hU : ∀ n,Measurable (U n)) (hU₀ : ∀ n,Measurable (U₀ n))
    (hP : ∀ n,Measurable (P n)) (hP₀ : ∀ n,Measurable (P₀ n))
    {C : ℝ} (hC : 0≤C) (hBound : ∀ᶠ n in atTop,∀ᵐ x ∂μ n,‖B n x‖≤C ∧ ‖B₀ n x‖≤C)
    {K M : ℝ≥0∞} (hK : K≠⊤) (hM : M≠⊤) (hSq : ∀ᶠ n in atTop,(∫⁻ x,‖A n x‖ₑ^2 ∂μ n)≤K) :
    let d n (x : Ω n) := max 1 ‖U n x‖*max 1 ‖P n x‖
    let d₀ n (x : Ω n) := max 1 ‖U₀ n x‖*max 1 ‖P₀ n x‖
    let f n (x : Ω n) := A n x*(B n x*(U n x*P n x)-B₀ n x*(U₀ n x*P₀ n x))
    let g (r : ℝ) (hr : 0<r) n (x : Ω n) := A n x*(B n x*(crossoverComplexClip r hr (U n x)*
      crossoverComplexClip r hr (P n x))-B₀ n x*(crossoverComplexClip r hr (U₀ n x)*crossoverComplexClip r hr (P₀ n x)))
    (∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (d n x)^4 ∂μ n)≤M ∧
      (∫⁻ x,ENNReal.ofReal (d₀ n x)^4 ∂μ n)≤M) →
    (∀ r>0,∀ hr : 0<r,(∀ᶠ n in atTop,Integrable (g r hr n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,g r hr n x ∂μ n) atTop (𝓝 0)) →
    (∀ᶠ n in atTop,Integrable (f n) (μ n)) ∧ Tendsto (fun n ↦ ∫ x,f n x ∂μ n) atTop (𝓝 0) := by
  intro d d₀ f g hMoment hClips
  have hf n : Measurable (f n) := (hA n).mul (((hB n).mul ((hU n).mul (hP n))).sub
    ((hB₀ n).mul ((hU₀ n).mul (hP₀ n))))
  have hd n : Measurable (d n) := (measurable_const.max (hU n).norm).mul (measurable_const.max (hP n).norm)
  have hd₀ n : Measurable (d₀ n) := (measurable_const.max (hU₀ n).norm).mul (measurable_const.max (hP₀ n).norm)
  let L := ENNReal.ofReal C*(K^(1/2:ℝ)*M^(1/2:ℝ)+K^(1/2:ℝ)*M^(1/2:ℝ))
  have hL : L≠⊤ := by
    unfold L
    have h : K^(1/2:ℝ)*M^(1/2:ℝ)≠⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨h,h⟩)
  let G (s : ℕ×ℕ) := g (s.2+1:ℝ) (by positivity)
  apply eventually_integrable_and_tendsto_of_independent_clip_approximations μ f hf G
    (fun _ ↦ 0) 0 tendsto_const_nhds
  · intro s
    exact hClips (s.2+1:ℝ) (by positivity) (by positivity)
  · intro e he
    have hInv : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (2/r)*L) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_id (α:=ℝ)) (a:=2))
      rw [ENNReal.ofReal_zero] at h
      simpa only [zero_mul,id_eq] using ENNReal.Tendsto.mul_const h (Or.inr hL)
    obtain ⟨RMin,hRMin⟩ := eventually_atTop.mp (hInv.eventually_le_const (ENNReal.ofReal_pos.mpr he))
    refine ⟨0,fun s _ ↦ ⟨RMin,?_⟩⟩
    intro R hR
    let r : ℝ := R+1
    have hr : 0<r := by unfold r; positivity
    filter_upwards [hSq,hBound,hMoment] with n hn hb hm
    let a (x : Ω n) := ‖A n x‖ₑ
    let p (x : Ω n) := (ENNReal.ofReal (d n x))^2
    let q (x : Ω n) := (ENNReal.ofReal (d₀ n x))^2
    have hP₂ : (∫⁻ x,(p x)^2 ∂μ n)≤M := by simpa only [p,← pow_mul] using hm.1
    have hQ₂ : (∫⁻ x,(q x)^2 ∂μ n)≤M := by simpa only [q,← pow_mul] using hm.2
    have hp := lintegral_mul_le_of_square_bounds (μ n) (hA n).enorm ((hd n).ennreal_ofReal.pow_const 2) hn hP₂
    have hq := lintegral_mul_le_of_square_bounds (μ n) (hA n).enorm ((hd₀ n).ennreal_ofReal.pow_const 2) hn hQ₂
    have hPoint : ∀ᵐ x ∂μ n,‖f n x-G (s,R) n x‖ₑ≤
        ENNReal.ofReal (2/r)*ENNReal.ofReal C*(a x*p x+a x*q x) := by
      filter_upwards [hb] with x hx
      let Δ := U n x*P n x-crossoverComplexClip r hr (U n x)*crossoverComplexClip r hr (P n x)
      let Δ₀ := U₀ n x*P₀ n x-crossoverComplexClip r hr (U₀ n x)*crossoverComplexClip r hr (P₀ n x)
      have hΔ : ‖Δ‖≤(2/r)*(d n x)^2 := norm_mul_sub_crossoverClippedPair_le _ _ hr
      have hΔ₀ : ‖Δ₀‖≤(2/r)*(d₀ n x)^2 := norm_mul_sub_crossoverClippedPair_le _ _ hr
      have heq : f n x-G (s,R) n x=A n x*(B n x*Δ-B₀ n x*Δ₀) := by unfold f G g Δ Δ₀ r; ring
      rw [heq,← ofReal_norm]
      have hBound : ‖A n x*(B n x*Δ-B₀ n x*Δ₀)‖≤(2/r)*C*(‖A n x‖*(d n x)^2+‖A n x‖*(d₀ n x)^2) := by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
        rw [norm_mul,norm_mul]
        calc
          _ ≤ ‖A n x‖*(C*((2/r)*(d n x)^2)+C*((2/r)*(d₀ n x)^2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hx.1 hΔ (norm_nonneg _) hC)
              (mul_le_mul hx.2 hΔ₀ (norm_nonneg _) hC)) (norm_nonneg _)
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal hBound).trans_eq ?_
      have hdpos : 0≤d n x := by unfold d; positivity
      have hd₀pos : 0≤d₀ n x := by unfold d₀; positivity
      simp only [a,p,q,← ofReal_norm,← ENNReal.ofReal_pow hdpos,← ENNReal.ofReal_pow hd₀pos]
      rw [← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (div_nonneg two_pos.le hr.le),← ENNReal.ofReal_mul (by positivity)]
    refine (lintegral_mono_ae hPoint).trans ?_
    have hap : Measurable (fun x ↦ a x*p x) := (hA n).enorm.mul ((hd n).ennreal_ofReal.pow_const 2)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_add_left hap]
    exact ((mul_le_mul' le_rfl (add_le_add hp hq)).trans_eq (by unfold L; rw [mul_assoc])).trans (hRMin r hR)

end NHBandPoisson
