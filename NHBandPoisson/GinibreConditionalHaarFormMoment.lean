module

public import NHBandPoisson.GinibreCoupledGaussianFormMoment
public import NHBandPoisson.GinibreGammaCouplingDistanceMoment
public import NHBandPoisson.GinibreQuadraticFormCouplingPower

/-! Conditional on any physical mass profile, Haar block directions
obey the Hermitian quadratic-form estimate from the Gaussian coupling. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {W L : ℕ}

theorem lintegral_add_five {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a b c d e : X→ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    (∫⁻ x,a x+b x+c x+d x+e x ∂μ)=
      (∫⁻ x,a x ∂μ)+(∫⁻ x,b x ∂μ)+(∫⁻ x,c x ∂μ)+(∫⁻ x,d x ∂μ)+(∫⁻ x,e x ∂μ) := by
  have h₁ : (∫⁻ x,a x+b x ∂μ)=(∫⁻ x,a x ∂μ)+(∫⁻ x,b x ∂μ) := lintegral_add_left ha b
  have h₂ : (∫⁻ x,a x+b x+c x ∂μ)=(∫⁻ x,a x+b x ∂μ)+(∫⁻ x,c x ∂μ) :=
    lintegral_add_left (ha.add hb) c
  have h₃ : (∫⁻ x,a x+b x+c x+d x ∂μ)=(∫⁻ x,a x+b x+c x ∂μ)+(∫⁻ x,d x ∂μ) :=
    lintegral_add_left ((ha.add hb).add hc) d
  have h₄ : (∫⁻ x,a x+b x+c x+d x+e x ∂μ)=(∫⁻ x,a x+b x+c x+d x ∂μ)+(∫⁻ x,e x ∂μ) :=
    lintegral_add_left (((ha.add hb).add hc).add hd) e
  rw [h₄,h₃,h₂,h₁]

theorem measurable_ginibreVectorOfBlockMass_uncurry :
    Measurable (Function.uncurry (ginibreVectorOfBlockMass (W:=W) (L:=L))) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_iff.mpr
  rintro ⟨b,j⟩
  exact (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply b).comp measurable_fst))).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp measurable_snd))

theorem ae_ginibreHaarBlockDirections_unit {W L : ℕ} (hW : 0<W) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)),∀ i,directionLengthSq (u i)=1 := by
  let _ : Nonempty (Fin W) := ⟨⟨0,hW⟩⟩
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (μ:=fun _ : Fin L ↦ kernelSphereLaw (Fin W)) i).quasiMeasurePreserving.ae
    (ae_kernelSphereLaw_length_eq_one (I:=Fin W))

set_option maxHeartbeats 4200000 in
theorem lintegral_ginibreHaarGammaDistanceMoment_le (L k : ℕ) (hL : 0<L) (m : ℕ) :
    let W := k+1
    let N := (W:ℝ)*L
    let d (p : (Fin L→Fin W→ℂ)×(Fin L→ℝ)) :=
      ‖ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1-
        ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) p.1‖
    (∫⁻ p,ENNReal.ofReal (d p^(2*m)) ∂((Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))).prod
      (Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1))))≤
      ENNReal.ofReal ((2/Real.sqrt W)^(2*m))*(((2*m).factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))) := by
  intro W N d
  let μ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let ν := Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1)
  have hW : 0<W := Nat.succ_pos _
  let _ : IsProbabilityMeasure (gammaMeasure W 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hW) zero_lt_one
  let f (p : (Fin L→Fin W→ℂ)×(Fin L→ℝ)) := ENNReal.ofReal (d p^(2*m))
  let C := ENNReal.ofReal ((2/Real.sqrt W)^(2*m))*(((2*m).factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))))
  have hm : Measurable (fun p : (Fin L→Fin W→ℂ)×(Fin L→ℝ) ↦ fun i ↦ p.2 i/N) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).div_const _
  have hw : Measurable (fun p : (Fin L→Fin W→ℂ)×(Fin L→ℝ) ↦ ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1) :=
    measurable_ginibreVectorOfBlockMass_uncurry.comp (hm.prodMk measurable_fst)
  have hv : Measurable (fun p : (Fin L→Fin W→ℂ)×(Fin L→ℝ) ↦ ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) p.1) :=
    measurable_ginibreVectorOfBlockMass_uncurry.comp
      ((measurable_const (a:=fun _ : Fin L ↦ (L:ℝ)⁻¹)).prodMk measurable_fst)
  have hf : Measurable f := ((hw.sub hv).norm.pow_const _).ennreal_ofReal
  change (∫⁻ p,f p ∂μ.prod ν)≤C
  rw [lintegral_prod f hf.aemeasurable]
  refine (lintegral_mono_ae (g:=fun _ ↦ C) ?_).trans_eq (by simp [lintegral_const])
  filter_upwards [ae_ginibreHaarBlockDirections_unit (L:=L) hW] with u hu
  exact lintegral_ginibreGammaCouplingDistance_pow_le L W hL hW m u hu

set_option maxHeartbeats 6800000 in
theorem lintegral_ginibreConditionalHaarForm_moment_le (L k r : ℕ) (hL : 0<L)
    (A : Matrix (Fin L×Fin (k+1)) (Fin L×Fin (k+1)) ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1)
    (m : Fin L→ℝ) (hm : ∀ i,0≤m i) (hm₁ : ∑ i,m i=1)
    {ε : ℝ} (hε : 0≤ε) (hMass : ∀ i,|(L:ℝ)*m i-1|≤ε) :
    let W := k+1
    let N := (W:ℝ)*L
    let p := 2*(r+1)
    let C (j : ℕ) := (j.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))
    let D (j : ℕ) := ENNReal.ofReal ((2/Real.sqrt W)^j)*C j
    let G := ENNReal.ofReal ((2/Real.sqrt N)^p)*C p
    (∫⁻ u : Fin L→Fin W→ℂ,ENNReal.ofReal
      (|ginibreHermitianForm A (ginibreVectorOfBlockMass m u)-A.trace.re/N|^p)
      ∂Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W)))≤
      ENNReal.ofReal ((10:ℝ)^p)*(G+ENNReal.ofReal (ε^p)+D p+ENNReal.ofReal (ε^(2*p))+D (2*p)) := by
  intro W N p C D G
  let U := Fin L→Fin W→ℂ
  let Y := Fin L→ℝ
  let μ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let ν := Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1)
  have hW : 0<W := Nat.succ_pos _
  let _ : IsProbabilityMeasure (gammaMeasure W 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hW) zero_lt_one
  let c := A.trace.re/N
  let v (u : U) := ginibreVectorOfBlockMass m u
  let b (u : U) := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
  let w (z : U×Y) := ginibreVectorOfBlockMass (fun i ↦ z.2 i/N) z.1
  let d (z : U×Y) := ‖w z-b z.1‖
  let f (u : U) := ENNReal.ofReal (|ginibreHermitianForm A (v u)-c|^p)
  let g (z : U×Y) := ENNReal.ofReal (|ginibreHermitianForm A (w z)-c|^p)
  let d₁ (z : U×Y) := ENNReal.ofReal (d z^p)
  let d₂ (z : U×Y) := ENNReal.ofReal (d z^(2*p))
  let e₁ := ENNReal.ofReal (ε^p)
  let e₂ := ENNReal.ofReal (ε^(2*p))
  let a := ENNReal.ofReal ((10:ℝ)^p)
  have hmY : Measurable (fun z : U×Y ↦ fun i ↦ z.2 i/N) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).div_const _
  have hw : Measurable w := measurable_ginibreVectorOfBlockMass_uncurry.comp (hmY.prodMk measurable_fst)
  have hb : Measurable (fun z : U×Y ↦ b z.1) :=
    measurable_ginibreVectorOfBlockMass_uncurry.comp
      ((measurable_const (a:=fun _ : Fin L ↦ (L:ℝ)⁻¹)).prodMk measurable_fst)
  have hv : Measurable v := measurable_ginibreVectorOfBlockMass_uncurry.comp
    ((measurable_const (a:=m)).prodMk measurable_id)
  have hForm := (continuous_ginibreHermitianForm A).measurable
  have hAbs (j : ℕ) : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x-c|^j)) :=
    ((continuous_abs.measurable.comp (measurable_id.sub_const _)).pow_const j).ennreal_ofReal
  have hf : Measurable f := (hAbs p).comp (hForm.comp hv)
  have hg : Measurable g := (hAbs p).comp (hForm.comp hw)
  have hd₁ : Measurable d₁ := ((hw.sub hb).norm.pow_const _).ennreal_ofReal
  have hd₂ : Measurable d₂ := ((hw.sub hb).norm.pow_const _).ennreal_ofReal
  have hUnit : ∀ᵐ z : U×Y ∂μ.prod ν,∀ i,directionLengthSq (z.1 i)=1 :=
    (measurePreserving_fst : MeasurePreserving (Prod.fst : U×Y→U) (μ.prod ν) μ)
      |>.quasiMeasurePreserving.ae (ae_ginibreHaarBlockDirections_unit hW)
  have hPoint : ∀ᵐ z : U×Y ∂μ.prod ν,f z.1≤a*(g z+e₁+d₁ z+e₂+d₂ z) := by
    filter_upwards [hUnit] with z hz
    have h := abs_ginibreHermitianForm_block_comparison_le hL A hContract m (fun i ↦ z.2 i/N)
      hm hm₁ z.1 hz c hε hMass
    have H := pow_ginibreQuadraticCoupling_bound (abs_nonneg _) (norm_nonneg _) hε h (2*r+1)
    have hP : 2*r+1+1=p := by unfold p; omega
    rw [hP] at H
    refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hD₁ : (∫⁻ z,d₁ z ∂μ.prod ν)≤D p := lintegral_ginibreHaarGammaDistanceMoment_le L k hL (r+1)
  have hD₂ : (∫⁻ z,d₂ z ∂μ.prod ν)≤D (2*p) := lintegral_ginibreHaarGammaDistanceMoment_le L k hL p
  have hG : (∫⁻ z,g z ∂μ.prod ν)≤G := lintegral_ginibreCoupledGaussianForm_moment_le L k hL A hA hContract p
  change (∫⁻ u,f u ∂μ)≤_
  rw [← (measurePreserving_fst : MeasurePreserving (Prod.fst : U×Y→U) (μ.prod ν) μ).lintegral_comp hf]
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul' _ _ (show a≠⊤ from ENNReal.ofReal_ne_top)]
  apply mul_le_mul' le_rfl
  let E₁ (_ : U×Y) := e₁
  let E₂ (_ : U×Y) := e₂
  have hE₁ : Measurable E₁ := measurable_const
  have hE₂ : Measurable E₂ := measurable_const
  change (∫⁻ z,g z+E₁ z+d₁ z+E₂ z+d₂ z ∂μ.prod ν)≤_
  rw [lintegral_add_five (μ.prod ν) (e:=d₂) hg hE₁ hd₁ hE₂]
  change (∫⁻ z,g z ∂μ.prod ν)+(∫⁻ _ : U×Y,e₁ ∂μ.prod ν)+(∫⁻ z,d₁ z ∂μ.prod ν)+
    (∫⁻ _ : U×Y,e₂ ∂μ.prod ν)+(∫⁻ z,d₂ z ∂μ.prod ν)≤_
  have hConst (c : ℝ≥0∞) : (∫⁻ _ : U×Y,c ∂μ.prod ν)=c :=
    (lintegral_const c).trans (by rw [measure_univ,mul_one])
  rw [hConst e₁,hConst e₂]
  exact add_le_add (add_le_add (add_le_add (add_le_add hG le_rfl) hD₁) le_rfl) hD₂

end NHBandPoisson
