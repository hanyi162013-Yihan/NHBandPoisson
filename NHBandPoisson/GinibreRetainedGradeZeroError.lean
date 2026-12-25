module

public import NHBandPoisson.GinibrePhysicalGradeZeroMean
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable
public import NHBandPoisson.GinibreScalarReferenceMarginals

/-! The retained triangular integral and the scalar determinant
can be replaced jointly by the flat source weight. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem lintegral_ginibreRetainedGradeZeroError_le {k l : ℕ}
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X[k,l]) (ν : Measure Y) (ω : Measure Z)
    [SFinite ν] [SFinite ω] (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤)
    (hw₂ : (∫⁻ x, (w x)^2 ∂ω)≤B)
    (a : ℂ) (z : Fin (k+1) → ℂ) (W : ℝ) (R : ℝ)
    (D : X[k,l]×Y×Z → ℂ) (hD : Measurable D) {M₀ M₂ H₂ : ℝ≥0∞} :
    let N := μ.prod (ν.prod (ω.withDensity w))
    let G (x : X[k,l]) := (ginibreRingPhysicalGradeZeroIntegral a x z W).toReal
    (∫⁻ x, ENNReal.ofReal |G x-R| ∂μ)≤M₀ →
    (∫⁻ x, ENNReal.ofReal ((G x)^2) ∂μ)≤M₂ →
    (∫⁻ x, ENNReal.ofReal (‖D x-1‖^2) ∂N)≤H₂ →
    (∫⁻ x : X[k,l]×Y×Z, ENNReal.ofReal ‖(G x.1:ℂ)*D x-(R:ℂ)‖ ∂N)≤
      B^(1/2:ℝ)*M₀+(B^(1/2:ℝ)*M₂)^(1/2:ℝ)*H₂^(1/2:ℝ) := by
  intro N G h₀ h₂ hD₂
  let E := X[k,l]×Y×Z
  have hG : Measurable G := (measurable_ginibreRingPhysicalGradeZeroIntegral a z W).ennreal_toReal
  let f (x : E) := ENNReal.ofReal (G x.1)
  let g (x : E) := ENNReal.ofReal ‖D x-1‖
  let e (x : E) := ENNReal.ofReal |G x.1-R|
  have hf : Measurable f := (hG.comp measurable_fst).ennreal_ofReal
  have hg : Measurable g := (hD.sub_const _).norm.ennreal_ofReal
  have hAbs : Measurable (fun x ↦ |G x-R|) := continuous_abs.measurable.comp (hG.sub_const R)
  have he : Measurable e := hAbs.ennreal_ofReal.comp measurable_fst
  have hDom (x : E) : ENNReal.ofReal ‖(G x.1:ℂ)*D x-(R:ℂ)‖≤e x+f x*g x := by
    have ht : (G x.1:ℂ)*D x-(R:ℂ)=((G x.1-R:ℝ):ℂ)+(G x.1:ℂ)*(D x-1) := by
      push_cast
      ring
    rw [ht]
    have h := norm_add_le (((G x.1-R:ℝ):ℂ)) ((G x.1:ℂ)*(D x-1))
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
      rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg])
  have hErr : (∫⁻ x, e x ∂N)≤B^(1/2:ℝ)*M₀ :=
    (lintegral_fst_ginibreScalarReference_le μ ν ω hν hω w hw hB hw₂
      (fun x ↦ ENNReal.ofReal |G x-R|) (hAbs.ennreal_ofReal)).trans (mul_le_mul' le_rfl h₀)
  have hF : (∫⁻ x, f x^2 ∂N)≤B^(1/2:ℝ)*M₂ := by
    have hEq (x : E) : f x^2=ENNReal.ofReal ((G x.1)^2) := by
      unfold f
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    simp_rw [hEq]
    exact (lintegral_fst_ginibreScalarReference_le μ ν ω hν hω w hw hB hw₂ _
      ((hG.pow_const _).ennreal_ofReal)).trans (mul_le_mul' le_rfl h₂)
  have hGe : (∫⁻ x, g x^2 ∂N)≤H₂ := by
    have hEq (x : E) : g x^2=ENNReal.ofReal (‖D x-1‖^2) := by
      unfold g
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hEq]
    exact hD₂
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS : (∫⁻ x, f x*g x ∂N)≤(∫⁻ x, f x^2 ∂N)^(1/2:ℝ)*(∫⁻ x, g x^2 ∂N)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq N hc hf.aemeasurable hg.aemeasurable
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_add_left he]
  exact add_le_add hErr (hCS.trans (mul_le_mul' (ENNReal.rpow_le_rpow hF (by norm_num))
    (ENNReal.rpow_le_rpow hGe (by norm_num))))

theorem exists_ginibreRetainedGradeZeroError_le {δ R ζ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (_hζ : 0≤ζ) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C M : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧ M≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        ∀ (a : ℂ) (z : Fin (k+1) → ℂ), ‖a‖≤1 →
        let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
        z₀≤R →
        ∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) (ω : Measure Z)
          [SFinite ν] [SFinite ω], ν Set.univ≤1 → ω Set.univ≤1 →
          ∀ (w : Z → ℝ≥0∞), Measurable w → ∀ {B : ℝ≥0∞}, B≠⊤ → (∫⁻ x, (w x)^2 ∂ω)≤B →
          let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
          let N := μ.prod (ν.prod (ω.withDensity w))
          let G (x : X[k,l]) := (ginibreRingPhysicalGradeZeroIntegral a x z W).toReal
          ∀ (D : X[k,l]×Y×Z → ℂ), Measurable D → ∀ H : ℝ≥0∞,
          (∫⁻ x, ENNReal.ofReal (‖D x-1‖^2) ∂N)≤H →
          (∫⁻ x : X[k,l]×Y×Z, ENNReal.ofReal ‖(G x.1:ℂ)*D x-(Real.exp (-z₀):ℂ)‖ ∂N)≤
            B^(1/2:ℝ)*(ENNReal.ofReal ζ+C*(ENNReal.ofReal ((l+1:ℝ)/W))^(1/2:ℝ))+
              (B^(1/2:ℝ)*M)^(1/2:ℝ)*H^(1/2:ℝ) := by
  obtain ⟨W₁,ε₁,η₁,C,hε₁,hη₁,hC,H₁⟩ := exists_ginibreRingPhysicalGradeZero_integrated_rate
    (R:=R) hδ hδ' k
  obtain ⟨W₂,ε₂,η₂,M,hε₂,hη₂,hM,H₂⟩ := exists_ginibreRingPhysicalGradeZero_squareMoment hδ hδ' k
  refine ⟨max W₁ W₂,min ε₁ ε₂,min η₁ η₂,C,M,lt_min hε₁ hε₂,lt_min hη₁ hη₂,hC,hM,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hR a z ha z₀ hz₀ Y Z iY iZ ν ω iν iω hν hω w hw B hB hw₂
    μ N G D hD H hH
  have h₁ := H₁ hL ((le_max_left _ _).trans hW₀) hW hq hBulk hε
    (hCut.trans (min_le_left _ _)) (hR.trans (min_le_left _ _)) a z ha hz₀
  have h₂ := H₂ hL ((le_max_right _ _).trans hW₀) hW hq hBulk hε
    (hCut.trans (min_le_right _ _)) (hR.trans (min_le_right _ _)) a z ha
  exact lintegral_ginibreRetainedGradeZeroError_le μ ν ω hν hω w hw hB hw₂ a z W
    (Real.exp (-z₀)) D hD (h₁.trans le_add_self) h₂ hH

end NHBandPoisson
