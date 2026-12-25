module

public import NHBandPoisson.CrossoverArcSpatialTraceComparison
public import NHBandPoisson.CrossoverArcSpatialBorderMeasurable
public import NHBandPoisson.CrossoverArcCompanionPinnedIntegral

/-! Conditional Cauchy–Schwarz applied separately to physical
location weights at each ordinary spectral pin. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

private theorem arc_lintegral_sqrt_product_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P F G : Ω→ℝ≥0∞} (hP : Measurable P) (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x,P x*(F x^(1/2:ℝ)*G x^(1/2:ℝ)) ∂μ) ≤
      (∫⁻ x,P x*F x ∂μ)^(1/2:ℝ)*(∫⁻ x,P x*G x ∂μ)^(1/2:ℝ) := by
  let ν := μ.withDensity P
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h₂
    ((hF.pow_const (1/2:ℝ)).aemeasurable) ((hG.pow_const (1/2:ℝ)).aemeasurable)
  have hPow (v : ℝ≥0∞) : (v^(1/2:ℝ))^(2:ℝ)=v := by
    rw [← ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one]
  change (∫⁻ x,F x^(1/2:ℝ)*G x^(1/2:ℝ) ∂μ.withDensity P) ≤
    (∫⁻ x,(F x^(1/2:ℝ))^(2:ℝ) ∂μ.withDensity P)^(1/2:ℝ)*
      (∫⁻ x,(G x^(1/2:ℝ))^(2:ℝ) ∂μ.withDensity P)^(1/2:ℝ) at h
  have hFG : Measurable (fun x ↦ F x^(1/2:ℝ)*G x^(1/2:ℝ)) :=
    (hF.pow_const (1/2:ℝ)).mul (hG.pow_const (1/2:ℝ))
  simp_rw [hPow] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hP hFG] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hP hF,lintegral_withDensity_eq_lintegral_mul _ hP hG] at h
  exact h

theorem lintegral_crossoverArc_sqrt_product_le_sum_location_moments
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    {P F G : Ω→ℝ≥0∞} (hP : Measurable P) (hF : Measurable F) (hG : Measurable G)
    (ω : I→Ω→ℝ≥0∞) (hω : ∀ j,Measurable (ω j)) (hSum : ∀ x,∑ j,ω j x=1) :
    (∫⁻ x,P x*(F x^(1/2:ℝ)*G x^(1/2:ℝ)) ∂μ) ≤
      ∑ j,(∫⁻ x,(P x*ω j x)*F x ∂μ)^(1/2:ℝ)*(∫⁻ x,(P x*ω j x)*G x ∂μ)^(1/2:ℝ) := by
  have hSplit (x : Ω) : P x*(F x^(1/2:ℝ)*G x^(1/2:ℝ))=
      ∑ j,(P x*ω j x)*(F x^(1/2:ℝ)*G x^(1/2:ℝ)) := by
    simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul,hSum,one_mul]
  simp_rw [hSplit]
  have hMeas (j : I) :
      Measurable (fun x ↦ (P x*ω j x)*(F x^(1/2:ℝ)*G x^(1/2:ℝ))) :=
    (hP.mul (hω j)).mul ((hF.pow_const (1/2:ℝ)).mul (hG.pow_const (1/2:ℝ)))
  rw [lintegral_finsetSum _ (fun j _ ↦ hMeas j)]
  exact Finset.sum_le_sum fun j _ ↦ arc_lintegral_sqrt_product_le _ (hP.mul (hω j)) hF hG

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
local notation "J" => Fin (l+1)
local notation "X" => Fin l → ℝ

def crossoverArcSpatialPinBorderSquare
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (b g : I→ℂ) (φ : U→ℝ≥0∞) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  ∫⁻ u : U,(crossoverArcSchurSpatialPinDensity d q γ (b ∘ d) u*φ u)*
    crossoverArcSpatialBorderSquaredMoment d q γ (b ∘ d) (b ∘ d) u
      (fun i ↦ g (d i)*u.val i (Sum.inl 0)) ∂complexUnitaryHaar R

theorem crossoverArcSpatialBorderMomentEnvelope_le_sum_location_moments
    {C : Type*} [Fintype C] (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (ε : ℂ) (δ f g : ℂ→I→ℂ) (ψ : ℂ→ℝ≥0∞)
    (ω : C→U→ℝ≥0∞) (hω : ∀ j, Measurable (ω j)) (hSum : ∀ u,∑ j,ω j u=1) :
    let b (a : ℂ) (i : I) := a-δ (a/ε) i
    crossoverArcSpatialBorderMomentEnvelope h hm ε δ f g ψ≤
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      ∫⁻ a : ℂ,ψ (a/ε)*∑ j,
        (crossoverArcSpatialPinBorderSquare h hm (b a) (f (a/ε)) (ω j))^(1/2:ℝ)*
        (crossoverArcSpatialPinBorderSquare h hm (b a) (g (a/ε)) (ω j))^(1/2:ℝ) := by
  intro b
  let d := schurFlagRingLayout h hm
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let P (a : ℂ) (u : U) := crossoverArcSchurSpatialPinDensity d q γ (b a ∘ d) u
  let V (a : ℂ) (v : I→ℂ) (u : U) :=
    crossoverArcSpatialBorderSquaredMoment d q γ (b a ∘ d) (b a ∘ d) u
      (fun i ↦ v (d i)*u.val i (Sum.inl 0))
  have hP (a : ℂ) : Measurable (P a) :=
    measurable_crossoverArcSchurSpatialPinDensity_family d q γ measurable_const measurable_id
  have hV (a : ℂ) (v : I→ℂ) : Measurable (V a v) := by
    apply measurable_crossoverArcSpatialBorderSquaredMoment_family d q γ measurable_const measurable_const
      _ measurable_id
    refine Measurable.of_eval fun i ↦ ?_
    exact (measurable_subtype_coe.eval_matrix (i:=i) (j:=Sum.inl 0)).const_mul _
  refine mul_le_mul' le_rfl (lintegral_mono fun a ↦ ?_)
  change (∫⁻ u : U,P a u*(ψ (a/ε)*(V a (f (a/ε)) u^(1/2:ℝ)*V a (g (a/ε)) u^(1/2:ℝ)))
    ∂complexUnitaryHaar R)≤_
  have he (u : U) : P a u*(ψ (a/ε)*(V a (f (a/ε)) u^(1/2:ℝ)*V a (g (a/ε)) u^(1/2:ℝ)))=
      ψ (a/ε)*(P a u*(V a (f (a/ε)) u^(1/2:ℝ)*V a (g (a/ε)) u^(1/2:ℝ))) := by ac_rfl
  have hMeas : Measurable (fun u ↦ P a u*(V a (f (a/ε)) u^(1/2:ℝ)*V a (g (a/ε)) u^(1/2:ℝ))) :=
    (hP a).mul (((hV a _).pow_const _).mul ((hV a _).pow_const _))
  simp_rw [he]
  rw [lintegral_const_mul _ hMeas]
  exact mul_le_mul' le_rfl (lintegral_crossoverArc_sqrt_product_le_sum_location_moments
    _ (hP a) (hV a _) (hV a _) ω hω hSum)

theorem crossoverArcSpatialPinBorderSquare_eq_companionDensity_at_zero
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ)
    (A : Finset J) (a : J→ℂ) (φ : X→ℝ≥0∞) :
    let d := schurFlagRingLayout h hm
    let b (i : I) := ε*a i.1
    let g (i : I) := if i.1∈A then 1 else 0
    ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
      crossoverArcSpatialPinBorderSquare h hm b g
        (fun u ↦ φ (crossoverArcLogFreeReadout (crossoverRankOneSchurBlockMass d u))) =
      crossoverRingArcSpatialCompanionDensityPathTest h hm A a ε 0 0 (fun _ ↦ 0) φ := by
  intro d b g
  unfold crossoverArcSpatialPinBorderSquare crossoverRingArcSpatialCompanionDensityPathTest
  congr 1
  apply lintegral_congr
  intro u
  have he : (crossoverRingArcSpatialSite A a ε 0 : I→ℂ)=b := by
    funext i
    simp [crossoverRingArcSpatialSite,b]
  simp only [he,mul_zero,zero_mul,add_zero,neg_zero,Complex.exp_zero,norm_one,one_pow,
    ENNReal.ofReal_one,one_mul]
  dsimp only [d,g]
  ac_rfl

end NHBandPoisson
