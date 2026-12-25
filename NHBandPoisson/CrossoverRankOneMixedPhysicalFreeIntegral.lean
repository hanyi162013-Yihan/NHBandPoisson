module

public import NHBandPoisson.CrossoverRankOneMixedReferenceCoordinates
public import NHBandPoisson.CrossoverRankOneMixedReferenceGradeMeasurable

/-! The regular physical mixed determinant integral equals its
separate-energy Gaussian expectation with both tangent normalizers. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (Fin l→ℝ) × (Fin l→ℝ)
local notation "Ω" => (J→ℝ) × (J→ℝ)
local notation "X₀" => Fin 1 × Fin 1
local notation "K" => X₀ × Fin l
local notation "A" => K⊕X₀

set_option maxHeartbeats 1600000 in
theorem measurable_eval_crossoverRankOneMixedFreeSourcePolynomial
    (hl : 3≤l+1) (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) :
    Measurable (fun v : V ↦ (crossoverRankOneMixedFreeSourcePolynomial ρ k a z m v).eval 1) := by
  let W := ((k+1:ℕ):ℝ)
  let B (v : V) := crossoverRankOneFreeArray v.1
  let Y := crossoverRankOneFreeAngularArray (l:=l) m
  let D (v : V) := crossoverRankOneRegularSiteEdge (B v) (Y v) (crossoverRankOneFiniteRegularMean k z (Y v)) a
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let U (v : V) :=
    (crossoverRankOneFreeRegularChart ρ m).indicator (fun v ↦
      Complex.exp ((crossoverRankOnePositiveScalarCorrection (‖a‖^2) W (B v):ℂ)+
        crossoverRankOneAngularScalarCorrection (‖z‖^2) W (Y v))) v
  let P := crossoverRankOneMixedFreeSourcePolynomial (l:=l) ρ k a z m
  have hb : Measurable B := continuous_crossoverRankOneFreeArray.measurable.comp measurable_fst
  have hy : Measurable Y := (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hD : Measurable D := measurable_crossoverRankOneRegularSiteEdge hl a hb hy
    ((measurable_crossoverRankOneFiniteRegularMean k z).comp hy)
  have hp : Measurable (fun v : V ↦ (crossoverRankOnePositiveScalarCorrection (‖a‖^2) W (B v):ℂ)) :=
    Complex.ofRealCLM.continuous.measurable.comp
      ((measurable_crossoverRankOnePositiveScalarCorrection _ _).comp hb)
  have hy' : Measurable (fun v : V ↦ crossoverRankOneAngularScalarCorrection (‖z‖^2) W (Y v)) :=
    (measurable_crossoverRankOneAngularScalarCorrection _ _).comp hy
  have hU : Measurable U := (Complex.continuous_exp.measurable.comp (hp.add hy')).indicator
    (measurableSet_crossoverRankOneFreeRegularChart ρ m)
  have hC (p : ℕ) : Measurable (fun v : V ↦ (P v).coeff p) := by
    change Measurable (fun v : V ↦ (Polynomial.C (U v)*
      crossoverRankOneFlatSourcePolynomial v.1 (Y v) (z-a) D₀.det (D v)).coeff p)
    simp only [Polynomial.coeff_C_mul]
    exact hU.mul (measurable_coeff_crossoverRankOneFlatSourcePolynomial measurable_fst hy hD _ _ p)
  have hDegree (v : V) : (P v).natDegree≤2*(l+1)+2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_crossoverRankOneFlatSourcePolynomial_le _ _ _ _ _)
  have hEval (v : V) : (P v).eval 1=∑ p∈Finset.range (2*(l+1)+3),(P v).coeff p := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hDegree v))]
    simp only [one_pow,mul_one]
  change Measurable (fun v : V ↦ (P v).eval 1)
  simp_rw [hEval]
  exact Finset.measurable_fun_sum _ (fun p _ ↦ hC p)

set_option maxHeartbeats 2500000 in
theorem integral_crossoverRankOnePhysicalMixedFreeDeterminant_eq_reference
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hl : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a z : ℂ) (ha : δ≤1-‖a‖^2) (hz : δ≤1-‖z‖^2)
    (m : ℤ) (Q : V→Matrix A K ℂ)
    (hQ : ∀ v, Matrix.fromCols (Q v) (ginibreCycleFrameAdjoint l
      (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray v.1))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let q := ‖a‖^2
    let q' := ‖z‖^2
    let W := ((k+1:ℕ):ℝ)
    let ν := crossoverGaussianBlockLaw (l+1)
    let μ := (volume : Measure (Fin l→ℝ)).prod volume
    let Z₀ := ginibreScalarTangentPartition l q W
    let Z₁ := ginibreScalarTangentPartition l q' W
    let γ := crossoverRankOneRadialCommonFactor k q'^(l+1)
    let w := (crossoverRankOneReferenceWindingWeight q' W (l+1) m:ℂ)
    let S := ((l+1:ℕ):ℂ)^2*(ginibreFlatAugmentedSiteEdge (l+1) a).det*
      crossoverNormalBorderSign (K⊕K) (X₀⊕X₀)
    (∫ v : V,crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m (Q v) v ∂μ)=
      (S*γ*w)*((Z₀.toReal:ℂ)*(Z₁.toReal:ℂ))*
        (∫ v : Ω,(crossoverRankOneMixedReferencePolynomial ρ k a z m v).eval 1*
          crossoverRankOneRegularRadialRatio k q'
            (crossoverRankOneMixedReferenceAngular k z m v) ∂ν.prod ν) := by
  intro q q' W ν μ Z₀ Z₁ γ w S
  let d (v : V) := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray v.1)+
    quadraticRingEnergy q' (crossoverRankOneFreeArray v.2)))
  let R (v : V) := crossoverRankOneRegularRadialRatio k q' (crossoverRankOneFreeAngularArray m v)
  let P := crossoverRankOneMixedFreeSourcePolynomial (l:=l) ρ k a z m
  let F (v : V) := (P v).eval 1*R v
  have hR : Measurable R := (measurable_crossoverRankOneRegularRadialRatio _ _).comp
    (continuous_crossoverRankOneFreeAngularArray m).measurable
  have hF : Measurable F :=
    (measurable_eval_crossoverRankOneMixedFreeSourcePolynomial hl ρ k a z m).mul hR
  have hPhys (v : V) : crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m (Q v) v=
      (S*γ*w)*((d v:ℂ)*F v) := by
    rw [crossoverRankOnePhysicalMixedFreeDeterminant_eq_weightedPolynomial hδ ρ k a z ha m v (Q v) (hQ v)]
    change S*(γ*w*(d v:ℂ))*(P v).eval 1*R v=(S*γ*w)*((d v:ℂ)*F v)
    unfold F
    ring
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hq' : q'≤1-δ := by unfold q'; linarith only [hz]
  have hL : 2≤l+1 := by omega
  obtain ⟨hZ₀,hZ₀',hZ₁,hZ₁',_⟩ := map_crossoverRankOneMixedFreeReferenceCoordinates_eq_density
    (sq_nonneg ‖a‖) (sq_nonneg ‖z‖) hδ hδ₁ hq hq' hW hL
  have hZ₀₀ : (Z₀.toReal:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hZ₀,hZ₀'⟩)
  have hZ₁₀ : (Z₁.toReal:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hZ₁,hZ₁'⟩)
  have hNorm : ((Z₀.toReal:ℂ)*(Z₁.toReal:ℂ))*((Z₀.toReal⁻¹:ℂ)*(Z₁.toReal⁻¹:ℂ))=1 := by
    push_cast
    field_simp [hZ₀₀,hZ₁₀]
  let C := crossoverRankOneMixedFreeReferenceCoordinates (l:=l) q q' W
  have hMap : (∫ v : Ω,F (C v) ∂ν.prod ν)=
      ((Z₀.toReal⁻¹:ℂ)*(Z₁.toReal⁻¹:ℂ))*(∫ v : V,(d v:ℂ)*F v ∂μ) :=
    integral_crossoverRankOneMixedFreeReference_eq_volume
      (sq_nonneg ‖a‖) (sq_nonneg ‖z‖) hδ hδ₁ hq hq' hW hL F hF
  have hRef (v : Ω) : F (C v)=
      (crossoverRankOneMixedReferencePolynomial ρ k a z m v).eval 1*
        crossoverRankOneRegularRadialRatio k q' (crossoverRankOneMixedReferenceAngular k z m v) := by
    unfold F P R C
    rw [crossoverRankOneMixedFreeSourcePolynomial_eq_reference,
      crossoverRankOneMixedFreeReferenceCoordinates_angular]
  simp_rw [hPhys]
  rw [integral_const_mul,← integral_congr_ae (ae_of_all _ hRef),hMap,mul_assoc (S*γ*w),
    ← mul_assoc ((Z₀.toReal:ℂ)*(Z₁.toReal:ℂ)),hNorm,one_mul]

end NHBandPoisson
