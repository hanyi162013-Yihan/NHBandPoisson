module

public import NHBandPoisson.GinibreScalarMomentJoin

/-! The scalar product error depends only on the measurable bounds for
its factors. The compression basis need not be selected measurably. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem norm_ginibreScalarFactor_error_le (J Z B : ℂ) (u θ E j b K : ℝ)
    (hj : ‖J-1‖≤j) (hb : ‖B-1‖≤b) (hB : ‖B‖≤K)
    (hZ : ∃ r : ℂ, ‖r‖≤E ∧ Z=Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+r)) :
    ‖J*Z*B-1‖≤K*((j+(|u|+E))*Real.exp (|u|+E)+(if θ=0 then 0 else 2))+b := by
  obtain ⟨r,hr,hZ⟩ := hZ
  let α := |u|+E
  let w : ℝ := if θ=0 then 0 else 2
  have hα : 0≤α := add_nonneg (abs_nonneg _) ((norm_nonneg _).trans hr)
  have hw : 0≤w := by unfold w; split_ifs <;> norm_num
  have hZ₀ : ‖Z‖≤Real.exp α := hZ ▸ ginibre_norm_exp_of_radial_phase_error_le _ _ _ hr
  have hZ₁ : ‖Z-1‖≤α*Real.exp α+w := hZ ▸ ginibre_norm_exp_sub_one_of_radial_phase_error_le _ _ _ hr
  have he : J*Z*B-1=((J-1)*Z+(Z-1))*B+(B-1) := by ring
  rw [he]
  have h : ‖(J-1)*Z+(Z-1)‖≤(j+α)*Real.exp α+w := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,add_mul,add_assoc]
    exact add_le_add (mul_le_mul hj hZ₀ (norm_nonneg _) ((norm_nonneg _).trans hj)) hZ₁
  calc
    _ ≤ ‖((J-1)*Z+(Z-1))*B‖+‖B-1‖ := norm_add_le _ _
    _ ≤ ((j+α)*Real.exp α+w)*K+b := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul h hB (norm_nonneg _) ((norm_nonneg _).trans h)) hb
    _ = _ := by unfold α w; ring

set_option maxHeartbeats 3600000 in
theorem lintegral_pow_ginibreScalarFactor_error_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J Z B : Ω → ℂ) (u θ E j b : Ω → ℝ)
    (hu : Measurable u) (hθ : Measurable θ) (hE : Measurable E) (hj : Measurable j) (hb : Measurable b)
    (hE₀ : ∀ x, 0≤E x) (hj₀ : ∀ x, 0≤j x) (hb₀ : ∀ x, 0≤b x)
    {K : ℝ} (hK : 0≤K) (p : ℕ) (hp : 0<p)
    (h : ∀ᵐ x ∂μ, ‖J x-1‖≤j x ∧ ‖B x-1‖≤b x ∧ ‖B x‖≤K ∧
      ∃ r : ℂ, ‖r‖≤E x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r)) :
    let α (x : Ω) := |u x|+E x
    let C := ENNReal.ofReal ((2:ℝ)^p)
    (∫⁻ x, ENNReal.ofReal (‖J x*Z x*B x-1‖^p) ∂μ)≤
      C*(ENNReal.ofReal (K^p)*C*
        (((∫⁻ x, ENNReal.ofReal ((j x+α x)^(2*p)) ∂μ)^(1/2:ℝ))*
          ((∫⁻ x, ENNReal.ofReal (Real.exp ((2*(p:ℝ))*α x)) ∂μ)^(1/2:ℝ))+
          C*μ {x | θ x≠0})+(∫⁻ x, ENNReal.ofReal ((b x)^p) ∂μ)) := by
  intro α C
  let f (x : Ω) := (j x+α x)*Real.exp (α x)
  let T : Set Ω := {x | θ x≠0}
  let v := T.indicator (fun _ : Ω ↦ (2:ℝ))
  let g (x : Ω) := K*(f x+v x)
  have hT : MeasurableSet T := (measurableSet_eq_fun hθ measurable_const).compl
  have hα : Measurable α := (continuous_abs.measurable.comp hu).add hE
  have hα₀ (x : Ω) : 0≤α x := add_nonneg (abs_nonneg _) (hE₀ x)
  have hf : Measurable f := (hj.add hα).mul (Real.measurable_exp.comp hα)
  have hf₀ (x : Ω) : 0≤f x := mul_nonneg (add_nonneg (hj₀ x) (hα₀ x)) (Real.exp_nonneg _)
  have hv : Measurable v := measurable_const.indicator hT
  have hv₀ (x : Ω) : 0≤v x := Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hg : Measurable g := (hf.add hv).const_mul K
  have hg₀ (x : Ω) : 0≤g x := mul_nonneg hK (add_nonneg (hf₀ x) (hv₀ x))
  have hv' (x : Ω) : v x=(if θ x=0 then 0 else 2) := by
    by_cases hx : θ x=0 <;> simp [v,T,hx]
  have hPt : (∫⁻ x, ENNReal.ofReal (‖J x*Z x*B x-1‖^p) ∂μ)≤
      ∫⁻ x, ENNReal.ofReal ((g x+b x)^p) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _) _ p
    simpa only [g,f,hv'] using norm_ginibreScalarFactor_error_le (J x) (Z x) (B x)
      (u x) (θ x) (E x) (j x) (b x) K hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hG : (∫⁻ x, ENNReal.ofReal ((g x)^p) ∂μ)≤
      ENNReal.ofReal (K^p)*C*((∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ)+(∫⁻ x, ENNReal.ofReal ((v x)^p) ∂μ)) := by
    have he (x : Ω) : ENNReal.ofReal ((g x)^p)=ENNReal.ofReal (K^p)*ENNReal.ofReal ((f x+v x)^p) := by
      unfold g
      rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hK _)]
    simp only [he]
    have hm : Measurable (fun x ↦ ENNReal.ofReal ((f x+v x)^p)) :=
      ((hf.add hv).pow_const p).ennreal_ofReal
    rw [lintegral_const_mul _ hm,mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_pow_add_ginibre_le μ f v hf hv hf₀ hv₀ p)
  have hV : (∫⁻ x, ENNReal.ofReal ((v x)^p) ∂μ)=C*μ T := by
    have he (x : Ω) : ENNReal.ofReal ((v x)^p)=T.indicator (fun _ : Ω ↦ C) x := by
      by_cases hx : x∈T <;> simp [v,C,hx,zero_pow hp.ne']
    simp only [he]
    rw [lintegral_indicator_const hT]
  let F (x : Ω) := ENNReal.ofReal ((j x+α x)^p)
  let H (x : Ω) := ENNReal.ofReal (Real.exp ((p:ℝ)*α x))
  have hF : Measurable F := ((hj.add hα).pow_const _).ennreal_ofReal
  have hH : Measurable H := (Real.measurable_exp.comp (hα.const_mul _)).ennreal_ofReal
  have hEq (x : Ω) : ENNReal.ofReal ((f x)^p)=F x*H x := by
    unfold f F H
    rw [mul_pow,← Real.exp_nat_mul,ENNReal.ofReal_mul (pow_nonneg (add_nonneg (hj₀ _) (hα₀ _)) _)]
  have hF₂ (x : Ω) : (F x)^2=ENNReal.ofReal ((j x+α x)^(2*p)) := by
    unfold F
    rw [← ENNReal.ofReal_pow (pow_nonneg (add_nonneg (hj₀ _) (hα₀ _)) _),← pow_mul,Nat.mul_comm p 2]
  have hH₂ (x : Ω) : (H x)^2=ENNReal.ofReal (Real.exp ((2*(p:ℝ))*α x)) := by
    unfold H
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc]
  have hCS := ginibreLIntegral_mul_le_sq μ hF.aemeasurable hH.aemeasurable
  simp only [hF₂,hH₂] at hCS
  refine hPt.trans ((lintegral_pow_add_ginibre_le μ g b hg hb hg₀ hb₀ p).trans ?_)
  apply mul_le_mul' le_rfl
  apply add_le_add _ le_rfl
  refine hG.trans (mul_le_mul' le_rfl (add_le_add ?_ hV.le))
  simp only [hEq]
  exact hCS

set_option maxHeartbeats 3200000 in
theorem lintegral_pow_ginibreScalarFactor_error_le_of_scale
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J Z B : Ω → ℂ) (u θ E j b : Ω → ℝ)
    (hu : Measurable u) (hθ : Measurable θ) (hE : Measurable E) (hj : Measurable j) (hb : Measurable b)
    (hE₀ : ∀ x, 0≤E x) (hj₀ : ∀ x, 0≤j x) (hb₀ : ∀ x, 0≤b x)
    {K : ℝ} (hK : 0≤K) {p : ℕ} (hp : 0<p)
    (h : ∀ᵐ x ∂μ, ‖J x-1‖≤j x ∧ ‖B x-1‖≤b x ∧ ‖B x‖≤K ∧
      ∃ r : ℂ, ‖r‖≤E x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r))
    {t cJ cA cT cB cW : ℝ≥0∞} (hJ : cJ≠⊤) (hA : cA≠⊤) (hT : cT≠⊤) (hB : cB≠⊤) (hW : cW≠⊤)
    (hpJ : (∫⁻ x, ENNReal.ofReal ((j x)^(2*p)) ∂μ)≤cJ*t^(2*p))
    (hpA : (∫⁻ x, ENNReal.ofReal ((|u x|+E x)^(2*p)) ∂μ)≤cA*t^(2*p))
    (hpT : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*(p:ℝ))*(|u x|+E x))) ∂μ)≤cT)
    (hpB : (∫⁻ x, ENNReal.ofReal ((b x)^p) ∂μ)≤cB*t^p)
    (hpW : μ {x | θ x≠0}≤cW*t^p) :
    let c := ENNReal.ofReal ((2:ℝ)^p)
    let a := (ENNReal.ofReal ((2:ℝ)^(2*p))*(cJ+cA))^(1/2:ℝ)
    let C := c*(ENNReal.ofReal (K^p)*c*(a*cT^(1/2:ℝ)+c*cW)+cB)
    C≠⊤ ∧ (∫⁻ x, ENNReal.ofReal (‖J x*Z x*B x-1‖^p) ∂μ)≤C*t^p := by
  intro c a C
  let α (x : Ω) := |u x|+E x
  let A := ENNReal.ofReal ((2:ℝ)^(2*p))*(cJ+cA)
  have hα : Measurable α := (continuous_abs.measurable.comp hu).add hE
  have hα₀ (x : Ω) : 0≤α x := add_nonneg (abs_nonneg _) (hE₀ x)
  have hBound : (∫⁻ x, ENNReal.ofReal ((j x+α x)^(2*p)) ∂μ)≤A*t^(2*p) := by
    refine (lintegral_pow_add_ginibre_le μ j α hj hα hj₀ hα₀ (2*p)).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add hpJ hpA)).trans_eq ?_
    unfold A
    ring
  have hHalf : ((t^(2*p))^(1/2:ℝ))=t^p := by
    rw [Nat.mul_comm 2 p,pow_mul,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hA' : A≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hJ,hA⟩)
  have ha : a≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA'
  have hc : c≠⊤ := ENNReal.ofReal_ne_top
  have hT' : cT^(1/2:ℝ)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT
  constructor
  · exact ENNReal.mul_ne_top hc (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ha hT',ENNReal.mul_ne_top hc hW⟩),hB⟩)
  · have hErr := lintegral_pow_ginibreScalarFactor_error_le μ J Z B u θ E j b hu hθ hE hj hb hE₀ hj₀ hb₀ hK p hp h
    refine hErr.trans ?_
    have hPr := mul_le_mul' (ENNReal.rpow_le_rpow hBound (show (0:ℝ)≤1/2 by norm_num))
      (ENNReal.rpow_le_rpow hpT (show (0:ℝ)≤1/2 by norm_num))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hHalf] at hPr
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl
      (add_le_add hPr (mul_le_mul' le_rfl hpW))) hpB)).trans_eq ?_
    unfold C a
    ring

end NHBandPoisson
