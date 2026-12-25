module

public import NHBandPoisson.GinibreRankOneRetainedMassMoments
public import NHBandPoisson.GinibreScalarReferenceMarginals
public import NHBandPoisson.GinibreRankOneCanonicalScalar
public import NHBandPoisson.GinibreClosedScalarMeasurable

/-! A square-integrable likelihood on the retained reference product
preserves the scale of the rank-one block mass moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "X[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)

set_option maxHeartbeats 4500000 in
theorem exists_ginibreRankOneRetainedMassMark_weightedMoment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞),0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε : ℝ},0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
      ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν],
      ∀ f : X[l]×Y→ℝ≥0∞,Measurable f →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreFrameClippingBox ε)
      let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
        (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
      (∫⁻ x : X[l]×Y,ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x.1))^m)*f x ∂μ.prod ν)≤
        C*(ν Set.univ)^(1/2:ℝ)*(∫⁻ x,f x^2 ∂μ.prod ν)^(1/2:ℝ)*
          ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m) := by
  obtain ⟨W₀,ε₀,η,C,hε₀,hη,hC,H⟩ := exists_ginibreRankOneRetainedMassMark_moment hδ hδ' (2*m)
  refine ⟨W₀,ε₀,η,C^(1/2:ℝ),hε₀,hη,ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,?_⟩
  intro l W hL hWide hW q ε hq hBulk hε hCut hRatio Y _ ν _ f hf μ B
  let a (x : X[l]) := ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x))^m)
  let s := ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)
  have hB : Measurable B := measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)
  have ha : Measurable a := ((measurable_ginibreRankOneGramMassDeviation.comp hB).pow_const _).ennreal_ofReal
  have hPow (v : ℝ) (hv : 0≤v) : (ENNReal.ofReal (v^m))^2=ENNReal.ofReal (v^(2*m)) := by
    rw [← ENNReal.ofReal_pow (pow_nonneg hv m),← pow_mul,mul_comm]
  have hAPow (x : X[l]) : a x^2=ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x))^(2*m)) :=
    hPow _ (norm_nonneg _)
  have hA : (∫⁻ x,a x^2 ∂μ)≤C*s^2 := by
    simp_rw [hAPow]
    rw [show s^2=ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^(2*m)) from hPow _ (Real.sqrt_nonneg _)]
    exact H hL hWide hW hq hBulk hε hCut hRatio
  have hFst : (∫⁻ x : X[l]×Y,a x.1^2 ∂μ.prod ν)=(∫⁻ x,a x^2 ∂μ)*ν Set.univ := by
    calc
      _ = ∫⁻ x : X[l]×Y,a x.1^2*(1:ℝ≥0∞) ∂μ.prod ν := by simp only [mul_one]
      _ = _ := by
        rw [lintegral_prod_mul (ha.pow_const 2).aemeasurable measurable_const.aemeasurable,lintegral_const,one_mul]
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS : (∫⁻ x : X[l]×Y,a x.1*f x ∂μ.prod ν)≤
      (∫⁻ x : X[l]×Y,a x.1^2 ∂μ.prod ν)^(1/2:ℝ)*(∫⁻ x,f x^2 ∂μ.prod ν)^(1/2:ℝ) := by
    simpa only [Function.comp_apply,Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) hc (ha.comp measurable_fst).aemeasurable hf.aemeasurable
  change (∫⁻ x : X[l]×Y,a x.1*f x ∂μ.prod ν)≤_
  refine hCS.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hFst.le.trans (mul_le_mul' hA le_rfl))
    (by norm_num : 0≤(1/2:ℝ))) le_rfl).trans_eq ?_)
  have hs : (s^2)^(1/2:ℝ)=s := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1/2:ℝ)),hs]
  ac_rfl

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral ginibreRingClosedScalarNormalized

set_option maxHeartbeats 5700000 in
theorem exists_ginibreRankOneRetainedMassMark_canonicalMoment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞),0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε : ℝ},0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
      ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν],
      ∀ (a : ℂ) (r : Y→Fin (l+1)→Matrix (Fin 1) (Fin 1) ℂ)
        (A : X[l]×Y→Fin (l+1)→ComplexUnitary (Fin 1)),
      Measurable r → Measurable A →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreFrameClippingBox ε)
      let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
        (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
      let z : Fin 1→ℂ := fun _ ↦ a
      let D (x : X[l]×Y) := ginibreCanonicalShiftedSchurIntegral a z W x.1 (r x.2) (A x)
      let S (x : X[l]×Y) := ginibreRingClosedScalarNormalized a z x.1 (r x.2) (A x)
      (∀ᵐ x ∂μ.prod ν,D x=S x) →
      ∀ {R : ℝ≥0∞},(∫⁻ x,ENNReal.ofReal (‖S x-1‖^2) ∂μ.prod ν)≤R →
      (∫⁻ x : X[l]×Y,ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x.1))^m)*
        ENNReal.ofReal ‖D x‖ ∂μ.prod ν)≤
        C*(ν Set.univ)^(1/2:ℝ)*(2*(R+(μ.prod ν) Set.univ))^(1/2:ℝ)*
          ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m) := by
  obtain ⟨W₀,ε₀,η,C,hε₀,hη,hC,H⟩ := exists_ginibreRankOneRetainedMassMark_weightedMoment hδ hδ' m
  refine ⟨W₀,ε₀,η,C,hε₀,hη,hC,?_⟩
  intro l W hL hWide hW q ε hq hBulk hε hCut hRatio Y _ ν _ a r A hr hA μ B z D S hEq R hError
  let f (x : X[l]×Y) := ENNReal.ofReal ‖D x‖
  have hD : Measurable D := (measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp
    (measurable_fst.prodMk ((hr.comp measurable_snd).prodMk hA))
  have hf : Measurable f := hD.norm.ennreal_ofReal
  have hS : Measurable S := measurable_ginibreRingClosedScalarNormalized a z measurable_fst
    (hr.comp measurable_snd) hA
  have hSq (x : X[l]×Y) : ‖S x‖^2≤2*(‖S x-1‖^2+1) := by
    have h := norm_add_le (S x-1) (1:ℂ)
    rw [sub_add_cancel, norm_one] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith only [sq_nonneg (‖S x-1‖-1)]
  have hE : (∫⁻ x,f x^2 ∂μ.prod ν)≤2*(R+(μ.prod ν) Set.univ) := by
    calc
      _ ≤ ∫⁻ x, 2*(ENNReal.ofReal (‖S x-1‖^2)+1) ∂μ.prod ν := by
        apply lintegral_mono_ae
        filter_upwards [hEq] with x hx
        rw [show f x=ENNReal.ofReal ‖S x‖ by unfold f; rw [hx],← ENNReal.ofReal_pow (norm_nonneg _)]
        refine (ENNReal.ofReal_le_ofReal (hSq x)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_add (sq_nonneg _) zero_le_one,
          ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        have hNorm : Measurable (fun x ↦ ENNReal.ofReal (‖S x-1‖^2)) :=
          (((hS.sub measurable_const).norm).pow_const _).ennreal_ofReal
        have hAdd : Measurable (fun x ↦ ENNReal.ofReal (‖S x-1‖^2)+1) := hNorm.add measurable_const
        rw [lintegral_const_mul (μ:=μ.prod ν) 2 hAdd,
          lintegral_add_left (μ:=μ.prod ν) hNorm (fun _ ↦ 1),lintegral_const,one_mul]
        exact mul_le_mul' le_rfl (add_le_add hError le_rfl)
  have h := H hL hWide hW hq hBulk hε hCut hRatio ν f hf
  exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hE (by norm_num))) le_rfl)

end NHBandPoisson
