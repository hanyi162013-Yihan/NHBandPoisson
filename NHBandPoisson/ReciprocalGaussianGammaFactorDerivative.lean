module

public import NHBandPoisson.ReciprocalGaussianGammaFactorLimit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiating the regularized first term gives its exact
right derivative at zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem hasDerivAt_inverseQuarterAffine {x t : ℝ} (h : 0 < 1+x*t) :
    HasDerivAt (fun y : ℝ ↦ (1+y*t)^(-1/4:ℝ)) ((-1/4:ℝ)*(1+x*t)^(-5/4:ℝ)*t) x := by
  have hD : HasDerivAt (fun y : ℝ ↦ 1+y*t) t x := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id x).mul_const t).const_add 1
  have hD' := hD.rpow_const (p:=(-1/4:ℝ)) (Or.inl h.ne')
  rw [show (-1/4:ℝ)-1 = -5/4 by norm_num] at hD'
  convert hD' using 1
  ring

private theorem abs_inverseQuarterAffine_slope_le {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    |((1+x*t)^(-1/4:ℝ)-1)/x| ≤ t/4 := by
  let f (y : ℝ) := (1+y*t)^(-1/4:ℝ)
  let d (y : ℝ) := (-1/4:ℝ)*(1+y*t)^(-5/4:ℝ)*t
  have hPos (y : ℝ) (hy : 0 ≤ y) : 0 < 1+y*t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy ht)
  have hf : ContinuousOn f (Icc 0 x) := fun y hy ↦
    (hasDerivAt_inverseQuarterAffine (hPos y hy.1)).continuousAt.continuousWithinAt
  have hd (y : ℝ) (hy : y ∈ Ioo 0 x) : HasDerivAt f (d y) y :=
    hasDerivAt_inverseQuarterAffine (hPos y hy.1.le)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f d hx hf hd
  have he' : d y = ((1+x*t)^(-1/4:ℝ)-1)/x := by
    simpa only [f,zero_mul,add_zero,Real.one_rpow,sub_zero] using he
  rw [← he']
  unfold d
  have hD : 1 ≤ 1+y*t := le_add_of_nonneg_right (mul_nonneg hy.1.le ht)
  have hR : 0 ≤ (1+y*t)^(-5/4:ℝ) := Real.rpow_nonneg (zero_le_one.trans hD) _
  have hU := Real.rpow_le_one_of_one_le_of_nonpos hD (show (-5/4:ℝ) ≤ 0 by norm_num)
  rw [abs_mul,abs_mul,abs_of_nonneg hR,abs_of_nonneg ht]
  norm_num
  rw [show -((5:ℝ)/4) = (-5:ℝ)/4 by ring]
  have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/4) hU) ht
  exact h.trans_eq (show (1/4:ℝ)*t = t/4 by ring)

set_option maxHeartbeats 5200000 in
theorem tendsto_reciprocalGaussianGammaFactor_slope_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (reciprocalGaussianGammaFactor b x-reciprocalGaussianGammaFactor b 0)/x)
      (𝓝[>] 0) (𝓝 (-(3/(16*b^2))*(1/(Real.sqrt Real.pi*Real.sqrt b)))) := by
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let G (t : ℝ) := t^(-1/4:ℝ)*Real.exp (-b^2*t)
  let H (x t : ℝ) := t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t)
  let D (t : ℝ) := G t*(t/4)
  let F (x t : ℝ) := (H x t-G t)/x
  have hGI : IntegrableOn G (Ioi 0) := by
    simpa only [G,zero_mul,add_zero,Real.one_rpow,mul_one] using
      integrableOn_fractionalGammaFactorIntegrand (x:=(0:ℝ)) hb le_rfl
  have hDE (t : ℝ) (ht : 0 < t) : D t = (1/4)*(t^((7/4:ℝ)-1)*Real.exp (-b^2*t)) := by
    have he : (7/4:ℝ)-1 = (-1/4:ℝ)+1 := by norm_num
    rw [he,Real.rpow_add ht,Real.rpow_one]
    unfold D G
    ring
  have hDI : IntegrableOn D (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((7/4:ℝ)-1)) (b:=b^2)
      (by norm_num) zero_lt_one (sq_pos_of_pos hb)
    simp only [Real.rpow_one] at h
    have h' : IntegrableOn (fun t : ℝ ↦ (1/4)*(t^((7/4:ℝ)-1)*Real.exp (-b^2*t))) (Ioi 0) :=
      h.const_mul (1/4)
    exact h'.congr_fun (fun t ht ↦ (hDE t ht).symm) measurableSet_Ioi
  have hFE (x t : ℝ) : F x t = G t*(((1+x*t)^(-1/4:ℝ)-1)/x) := by unfold F H G; ring
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hM : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    hX.mono fun x hx ↦ (((integrableOn_fractionalGammaFactorIntegrand hb hx.le).sub hGI).div_const x).aestronglyMeasurable
  have hBd : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F x t‖ ≤ D t := by
    filter_upwards [hX] with x hx
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hG : 0 ≤ G t := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [hFE,Real.norm_eq_abs,abs_mul,abs_of_nonneg hG]
    exact mul_le_mul_of_nonneg_left (abs_inverseQuarterAffine_slope_le hx ht.le) hG
  have hLim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun x ↦ F x t) (𝓝[>] 0) (𝓝 (-D t)) := by
    apply ae_of_all
    intro t
    have h := hasDerivAt_inverseQuarterAffine (x:=0) (t:=t) (by norm_num)
    have h' := h.tendsto_slope_zero_right
    simp only [zero_add,zero_mul,add_zero,Real.one_rpow,mul_one,smul_eq_mul] at h'
    have he : (-1/4:ℝ)*t = -(t/4) := by ring
    rw [he] at h'
    have h'' := h'.const_mul (G t)
    have hE : G t * -(t/4) = -D t := by unfold D; ring
    rw [hE] at h''
    exact h''.congr fun x ↦ by rw [hFE]; ring
  have hT := (tendsto_integral_filter_of_dominated_convergence D hM hBd hDI hLim).const_mul c
  have hCG : c*(∫ t in Ioi (0:ℝ), G t) = 1/(Real.sqrt Real.pi*Real.sqrt b) := by
    simpa only [reciprocalGaussianGammaFactor,c,G,zero_mul,add_zero,Real.one_rpow,mul_one] using
      reciprocalGaussianGammaFactor_zero hb
  have hG : (∫ t in Ioi (0:ℝ), G t) = (1/b^2)^(3/4:ℝ)*Real.Gamma (3/4) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/4:ℝ)) (by norm_num) (sq_pos_of_pos hb)
    convert h using 3 <;> norm_num [G,neg_mul]
  have hD : (∫ t in Ioi (0:ℝ), D t) = (3/(16*b^2))*(∫ t in Ioi (0:ℝ), G t) := by
    calc
      _ = ∫ t in Ioi (0:ℝ), (1/4)*(t^((7/4:ℝ)-1)*Real.exp (-b^2*t)) :=
        setIntegral_congr_fun measurableSet_Ioi hDE
      _ = _ := by
        rw [integral_const_mul,show (∫ t in Ioi (0:ℝ), t^((7/4:ℝ)-1)*Real.exp (-b^2*t)) =
          (1/b^2)^(7/4:ℝ)*Real.Gamma (7/4) by
            simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 7/4)
              (sq_pos_of_pos hb),hG]
        rw [show (7/4:ℝ) = 3/4+1 by norm_num,Real.Gamma_add_one (by norm_num),
          Real.rpow_add (by positivity : 0 < 1/b^2),Real.rpow_one]
        ring
  rw [integral_neg,hD,show c*-((3/(16*b^2))*(∫ t in Ioi (0:ℝ), G t)) =
      -(3/(16*b^2))*(c*(∫ t in Ioi (0:ℝ), G t)) by ring,hCG] at hT
  refine hT.congr' ?_
  filter_upwards [hX] with x hx
  change c*(∫ t in Ioi (0:ℝ), F x t) = _
  unfold F
  rw [integral_div,integral_sub (integrableOn_fractionalGammaFactorIntegrand hb hx.le) hGI]
  simp only [reciprocalGaussianGammaFactor,c,G,zero_mul,add_zero,Real.one_rpow,mul_one]
  ring

end NHBandPoisson
