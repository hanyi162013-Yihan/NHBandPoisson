module

public import NHBandPoisson.CenteredRingGaussianInnovation
public import NHBandPoisson.GaussianWeightedPrefixMax
public import NHBandPoisson.GaussianMatrixCovarianceBound
public import NHBandPoisson.GaussianMatrixMomentDual

/-! Weighted prefixes of the actual scalar tangent bridge have moments
uniform in the number of sites and the choice of bounded coefficients. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Matrix

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => RingIncrements (n+1)
local notation "E" => EuclideanSpace ℝ I

theorem exists_quadraticRingGaussianIncrementLaw_covariance_bound {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C₀ > (0:ℝ), ∀ (n : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      let v := (C₀/W).toNNReal
      ∃ S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ, S.PosSemidef ∧
        ((v:ℝ) • 1-S).PosSemidef ∧
        (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))).map
          (fun x ↦ WithLp.toLp 2 x.val) = multivariateGaussian 0 S := by
  obtain ⟨D,hD,hInn⟩ := exists_quadraticRingGaussianIncrementLaw_centered_innovation_of_bulk hδ hδ'
  refine ⟨D^2,by positivity,?_⟩
  intro n q W hq hq' hW v
  obtain ⟨A,hCol,hRow,hZero,hLaw⟩ := hInn hq hq' n
  let a := (Real.sqrt W)⁻¹
  let B := a • A
  have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.mpr hW)
  have hNorm : ‖rectangularEuclideanLinear B‖≤a*D := by
    apply norm_rectangularEuclideanLinear_le_of_sum_abs B (by positivity)
    · intro i
      simp only [B,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_abs_matrix_col_le_of_sum_abs_mulVec_le Aᵀ hRow i) ha.le
    · intro j
      simp only [B,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_abs_matrix_col_le_of_sum_abs_mulVec_le A hCol j) ha.le
  have hv : (v:ℝ)=(a*D)^2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold a
    rw [mul_pow,inv_pow,Real.sq_sqrt hW.le]
    ring
  refine ⟨B*Bᴴ,posSemidef_self_mul_conjTranspose B,?_,?_⟩
  · rw [hv]
    exact posSemidef_smul_one_sub_gram B (by positivity) hNorm
  · let u (x : RingIncrements (n+1)) : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 x.val
    let f := scaledCenteredRingIncrement n W
    let z := rectangularEuclideanLinear A
    let ν := stdGaussian (EuclideanSpace ℝ (Fin (n+1)))
    have hu : Measurable u := (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).measurable.comp measurable_subtype_coe
    have hf : Measurable f := (continuous_scaledCenteredRingIncrement n W).measurable
    have hz : Measurable z := z.continuous.measurable
    have hEq : u ∘ f ∘ z = rectangularEuclideanLinear B := by
      funext x
      apply PiLp.ext
      intro i
      have hZ := hZero x.ofLp
      simp only [Function.comp_apply,u,f,scaledCenteredRingIncrement,addRingMeanEquiv_symm_fst]
      change a*(quadraticRingCenteredIncrement (z x) i)=rectangularEuclideanLinear B x i
      simp only [quadraticRingCenteredIncrement,rectangularEuclideanLinear_apply,z,B,Matrix.smul_mulVec,
        Pi.smul_apply,smul_eq_mul]
      rw [hZ,zero_div,sub_zero]
    change (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))).map u = _
    rw [hLaw hW,Measure.map_map hu hf,Measure.map_map (hu.comp hf) hz]
    change ν.map (u ∘ f ∘ z)=_
    rw [hEq,map_stdGaussian_rectangularEuclideanLinear]

theorem exists_quadraticRingWeightedPrefix_evenMoments {δ : ℝ} (hδ : 0<δ)
    (hδ' : δ≤1) (p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) (b : Fin (n+1) → ℝ) {A : ℝ}, 0<A → (∀ i, |b i| ≤ A) →
      let μ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
      let X (x : RingIncrements (n+1)) := ‖gaussianWeightedPrefixPath b (WithLp.toLp 2 x.val)‖
      Integrable (fun x ↦ (X x)^(p*2)) μ ∧
        (∫ x, (X x)^(p*2) ∂μ) ≤ K * (A*Real.sqrt ((n+1:ℝ)/W))^(p*2) := by
  obtain ⟨C,hC,hCov⟩ := exists_quadraticRingGaussianIncrementLaw_covariance_bound hδ hδ'
  obtain ⟨K,hK,hMom⟩ := exists_integral_norm_gaussianWeightedPrefixPath_evenPow_le p
  refine ⟨K*(Real.sqrt C)^(p*2),by positivity,?_⟩
  intro q W hq hq' hW n b A hA hb μ X
  obtain ⟨S,hS,hSD,hLaw⟩ := hCov n hq hq' hW
  let σ := Real.sqrt C*(A*Real.sqrt ((n+1:ℝ)/W))
  have hσ : 0<σ := by unfold σ; positivity
  have hVar : (((C/W).toNNReal : ℝ≥0):ℝ)*A^2*((n+1:ℕ):ℝ)≤σ^2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold σ
    rw [Nat.cast_add,Nat.cast_one,mul_pow,mul_pow,Real.sq_sqrt hC.le,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  let u (x : RingIncrements (n+1)) : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 x.val
  let F (z : EuclideanSpace ℝ (Fin (n+1))) := ‖gaussianWeightedPrefixPath b z‖^(p*2)
  have hU : Measurable u := (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).measurable.comp measurable_subtype_coe
  have hF : Measurable F := ((gaussianWeightedPrefixPath b).continuous.norm.pow _).measurable
  have h := hMom hS hSD b hA.le hb hσ hVar
  have hI : Integrable F (μ.map u) := by
    rw [hLaw]
    exact h.1
  refine ⟨hI.comp_measurable hU,?_⟩
  change (∫ x, F (u x) ∂μ)≤_
  rw [← integral_map hU.aemeasurable hF.aestronglyMeasurable,hLaw]
  exact h.2.trans_eq (by unfold σ; rw [mul_pow]; ring)

end NHBandPoisson
