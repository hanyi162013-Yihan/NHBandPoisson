module

public import NHBandPoisson.QuadraticRingInterpolatedTightness
public import NHBandPoisson.GaussianWeightedPrefixMax

/-! Deterministic frozen weights on the free cyclic driver obey a
uniform Gaussian maximal moment bound at the crossover scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

theorem posSemidef_quadraticRingReferenceCovariance_upper
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (l : ℕ) :
    let K : Matrix (Fin (l+1)) (Fin (l+1)) ℝ := W⁻¹ • (flatScorePrecision q (l+1))⁻¹
    let b := (2*δ/9)⁻¹/W
    K.PosSemidef ∧ (b • 1-K).PosSemidef := by
  intro K b
  have hK : K.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hb : 0≤b := by unfold b; positivity
  refine ⟨hK,Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨((Matrix.PosSemidef.one.smul hb).isHermitian).sub hK.isHermitian,?_⟩⟩
  intro u
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
  apply sub_nonneg.mpr
  unfold K
  rw [Matrix.smul_mulVec,dotProduct_smul]
  have h := mul_le_mul_of_nonneg_left (dotProduct_flatScorePrecision_inv_mulVec_le hq hδ hδ' hBulk u)
    (inv_nonneg.mpr hW.le)
  refine h.trans_eq ?_
  change W⁻¹*((∑ i,u i^2)/(2*δ/9))=b*(u ⬝ᵥ u)
  unfold b dotProduct
  simp_rw [pow_two]
  ring

theorem exists_crossover_freeGaussianWeightedPrefix_evenMoments {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (p : ℕ) :
    ∃ C>0,∀ {q W : ℝ},0≤q → q≤1-δ → 0<W → ∀ (l : ℕ) (b : Fin (l+1)→ℝ) {A : ℝ},
      0<A → (∀ i,|b i|≤A) →
      let μ := quadraticRingReferenceGaussian q W (l+1)
      let G (x : EuclideanSpace ℝ (Fin (l+1))) := ‖gaussianWeightedPrefixPath b x‖^(p*2)
      Integrable G μ ∧ (∫ x,G x ∂μ)≤C*(A*Real.sqrt ((l+1:ℝ)/W))^(p*2) := by
  obtain ⟨K,hK,H⟩ := exists_integral_norm_gaussianWeightedPrefixPath_evenPow_le p
  let c := (2*δ/9)⁻¹
  have hc : 0<c := by unfold c; positivity
  refine ⟨K*(Real.sqrt c)^(p*2),by positivity,?_⟩
  intro q W hq hBulk hW l b A hA hb μ G
  let σ := Real.sqrt c*(A*Real.sqrt ((l+1:ℝ)/W))
  have hσ : 0<σ := by unfold σ; positivity
  let S : Matrix (Fin (l+1)) (Fin (l+1)) ℝ := W⁻¹ • (flatScorePrecision q (l+1))⁻¹
  let v : ℝ≥0 := (c/W).toNNReal
  have hv : (v:ℝ)=c/W := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hS,hUpper⟩ := posSemidef_quadraticRingReferenceCovariance_upper hq hδ hδ' hBulk hW l
  change ((c/W) • 1-S).PosSemidef at hUpper
  rw [← hv] at hUpper
  have hScale : (v:ℝ)*A^2*((l+1:ℕ):ℝ)≤σ^2 := by
    rw [hv]
    unfold σ
    rw [Nat.cast_add,Nat.cast_one,mul_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have h := H hS hUpper b hA.le hb hσ hScale
  refine ⟨h.1,h.2.trans_eq ?_⟩
  unfold σ
  rw [mul_pow,mul_assoc]

end NHBandPoisson
