module

public import NHBandPoisson.CrossoverRankOneMixedPhysicalRegularBound

/-! The reference-law integrability of the regular density transfers
to its physical volume integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (Fin l→ℝ) × (Fin l→ℝ)
local notation "Ω" => (J→ℝ) × (J→ℝ)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l
local notation "A" => P ⊕ X

theorem integrable_crossoverRankOneMixedFreeReference_mul
    {q q' δ W : ℝ} (hq : 0≤q) (hq' : 0≤q') (hδ : 0<δ) (hδ₁ : δ≤1)
    (hBulk : q≤1-δ) (hBulk' : q'≤1-δ) (hW : 0<W) (hL : 2≤l+1) (g : V→ℂ)
    (hg : Measurable g) :
    let C := crossoverRankOneMixedFreeReferenceCoordinates (l:=l) q q' W
    let ν := crossoverGaussianBlockLaw (l+1)
    let μ := (volume : Measure (Fin l→ℝ)).prod (volume : Measure (Fin l→ℝ))
    Integrable (g ∘ C) (ν.prod ν) →
      Integrable (fun x : V ↦ (Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
        quadraticRingEnergy q' (crossoverRankOneFreeArray x.2))):ℂ)*g x) μ := by
  intro C ν μ h
  obtain ⟨hZ,hZtop,hZ',hZ'top,hLaw⟩ :=
    map_crossoverRankOneMixedFreeReferenceCoordinates_eq_density hq hq' hδ hδ₁ hBulk hBulk' hW hL
  let Z := ginibreScalarTangentPartition l q W
  let Z' := ginibreScalarTangentPartition l q' W
  let f := ginibreScalarTangentFreeWeight (n:=l) q W
  let f' := ginibreScalarTangentFreeWeight (n:=l) q' W
  let F (x : V) := f x.1*f' x.2
  let d (x : V) := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
    quadraticRingEnergy q' (crossoverRankOneFreeArray x.2)))
  have hF (x : V) : F x=ENNReal.ofReal (d x) := by
    unfold F f f' d ginibreScalarTangentFreeWeight crossoverRankOneFreeArray
    rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hFm : Measurable F :=
    ((measurable_ginibreScalarTangentFreeWeight _ _).comp measurable_fst).mul
      ((measurable_ginibreScalarTangentFreeWeight _ _).comp measurable_snd)
  have hD : Measurable d := by
    have he : (fun x ↦ (F x).toReal)=d := funext fun x ↦ by
      rw [hF,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact he ▸ hFm.ennreal_toReal
  have hC : Measurable C := (continuous_crossoverRankOneMixedFreeReferenceCoordinates q q' W).measurable
  have hr : Integrable g ((ν.prod ν).map C) := (integrable_map_measure hg.aestronglyMeasurable hC.aemeasurable).mpr h
  rw [hLaw] at hr
  have hNorm := hr.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hFm (hg.norm.ennreal_ofReal)] at hNorm
  change (Z⁻¹*Z'⁻¹)*(∫⁻ x,F x*ENNReal.ofReal ‖g x‖ ∂μ)<⊤ at hNorm
  have hNZ : (Z⁻¹*Z'⁻¹)≠0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hZtop) (ENNReal.inv_ne_zero.mpr hZ'top)
  have hInt : (∫⁻ x,F x*ENNReal.ofReal ‖g x‖ ∂μ)<⊤ := by
    by_contra! hTop
    rw [top_le_iff.mp hTop,ENNReal.mul_top hNZ] at hNorm
    exact (lt_irrefl ⊤) hNorm
  refine ⟨((Complex.continuous_ofReal.measurable.comp hD).mul hg).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_eq_of_lt ?_ hInt
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ‖(d x:ℂ)*g x‖=F x*ENNReal.ofReal ‖g x‖
  have hx : 0≤d x := Real.exp_nonneg _
  rw [hF,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,ENNReal.ofReal_mul hx]


set_option maxHeartbeats 2600000 in
theorem integrable_crossoverRankOnePhysicalMixedFreeDeterminant
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hl : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a z : ℂ) (ha : δ≤1-‖a‖^2) (hz : δ≤1-‖z‖^2)
    (m : ℤ) (Q : V→Matrix A P ℂ)
    (hQ : ∀ v, Matrix.fromCols (Q v) (ginibreCycleFrameAdjoint l
      (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray v.1))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let ν := crossoverGaussianBlockLaw (l+1)
    Integrable (fun v : Ω ↦ (crossoverRankOneMixedReferencePolynomial ρ k a z m v).eval 1*
      crossoverRankOneRegularRadialRatio k (‖z‖^2) (crossoverRankOneMixedReferenceAngular k z m v)) (ν.prod ν) →
    Integrable (fun v : V ↦ crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m (Q v) v)
      ((volume : Measure (Fin l→ℝ)).prod (volume : Measure (Fin l→ℝ))) := by
  intro ν h
  let q := ‖a‖^2
  let q' := ‖z‖^2
  let W := ((k+1:ℕ):ℝ)
  let C := crossoverRankOneMixedFreeReferenceCoordinates (l:=l) q q' W
  let P₀ := crossoverRankOneMixedFreeSourcePolynomial (l:=l) ρ k a z m
  let R (v : V) := crossoverRankOneRegularRadialRatio k q' (crossoverRankOneFreeAngularArray m v)
  let F (v : V) := (P₀ v).eval 1*R v
  have hR : Measurable R := (measurable_crossoverRankOneRegularRadialRatio _ _).comp
    (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hF : Measurable F := (measurable_eval_crossoverRankOneMixedFreeSourcePolynomial hl ρ k a z m).mul hR
  have hRef (v : Ω) : F (C v)=
      (crossoverRankOneMixedReferencePolynomial ρ k a z m v).eval 1*
        crossoverRankOneRegularRadialRatio k q' (crossoverRankOneMixedReferenceAngular k z m v) := by
    unfold F P₀ R C
    rw [crossoverRankOneMixedFreeSourcePolynomial_eq_reference,crossoverRankOneMixedFreeReferenceCoordinates_angular]
  have hG : Integrable (F ∘ C) (ν.prod ν) := h.congr (ae_of_all _ fun v ↦ (hRef v).symm)
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hq' : q'≤1-δ := by unfold q'; linarith only [hz]
  have hL : 2≤l+1 := by omega
  have hi := integrable_crossoverRankOneMixedFreeReference_mul (sq_nonneg ‖a‖) (sq_nonneg ‖z‖)
    hδ hδ₁ hq hq' hW hL F hF hG
  let γ := crossoverRankOneRadialCommonFactor k q'^(l+1)
  let w := (crossoverRankOneReferenceWindingWeight q' W (l+1) m:ℂ)
  let S := ((l+1:ℕ):ℂ)^2*(ginibreFlatAugmentedSiteEdge (l+1) a).det*crossoverNormalBorderSign (P⊕P) (X⊕X)
  apply (hi.const_mul (S*γ*w)).congr
  refine ae_of_all _ fun v ↦ ?_
  dsimp only
  rw [crossoverRankOnePhysicalMixedFreeDeterminant_eq_weightedPolynomial hδ ρ k a z ha m v (Q v) (hQ v)]
  change (S*γ*w)*((_:ℂ)*F v)=S*(γ*w*(_ : ℂ))*(P₀ v).eval 1*R v
  unfold F
  ring

end NHBandPoisson
