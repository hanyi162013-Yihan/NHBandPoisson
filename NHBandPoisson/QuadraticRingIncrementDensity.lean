module

public import NHBandPoisson.GaussianPrecisionDensity
public import NHBandPoisson.QuadraticRingMeanSplit
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The Gaussian ring increment law has a normalized quadratic
Gibbs density with respect to the pinned-coordinate Haar measure. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal Matrix NNReal

namespace NHBandPoisson

theorem exists_quadraticRingReferenceGaussian_eq_density {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (ℓ : ℕ) :
    ∃ C > (0:ℝ), quadraticRingReferenceGaussian q W ℓ = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin ℓ) ↦ ENNReal.ofReal (C*Real.exp (-W*quadraticRingEnergy q x.ofLp))) := by
  let H := flatScorePrecision q ℓ
  let K := W⁻¹ • H⁻¹
  have hH : H.PosDef := posDef_flatScorePrecision hq hδ hδ' hBulk ℓ
  have hK : K.PosDef := hH.inv.smul (inv_pos.mpr hW)
  let w : ℝˣ := Units.mk0 W hW.ne'
  let _ : Invertible H := hH.isUnit.invertible
  have hInv : K⁻¹ = W • H := by
    have h := Matrix.inv_smul' H⁻¹ w⁻¹ ((Matrix.isUnit_iff_isUnit_det _).mp hH.inv.isUnit)
    simpa only [K,w,Units.smul_def,Units.val_inv_eq_inv_val,Units.val_mk0,
      inv_inv,Matrix.inv_inv_of_invertible] using h
  obtain ⟨C,hC,h⟩ := exists_multivariateGaussian_zero_eq_precisionDensity hK
  refine ⟨C,hC,?_⟩
  change multivariateGaussian 0 K = _
  rw [h,hInv]
  congr 1
  funext x
  rw [Matrix.smul_mulVec,dotProduct_smul,flatScorePrecision_mulVec]
  change ENNReal.ofReal (C*Real.exp (-(W*(∑ i, x i*flatScoreLinear q ℓ x.ofLp i))/2)) =
    ENNReal.ofReal (C*Real.exp (-W*quadraticRingEnergy q x.ofLp))
  unfold quadraticRingEnergy
  congr 3
  ring

def quadraticRingIncrementWeight {ℓ : ℕ} (q W : ℝ) (y : RingIncrements ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q y.val))

theorem measurable_quadraticRingIncrementWeight (q W : ℝ) (ℓ : ℕ) :
    Measurable (quadraticRingIncrementWeight (ℓ:=ℓ) q W) := by
  unfold quadraticRingIncrementWeight
  simp_rw [quadraticRingEnergy_eq]
  have hEval (i : Fin ℓ) : Continuous (fun y : RingIncrements ℓ ↦ y.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have h₁ := continuous_finsetSum Finset.univ (fun i _ ↦ (hEval i).pow 2)
  have h₂ := continuous_finsetSum Finset.univ
    (fun i _ ↦ ((hEval i).sub (hEval ((finRotate ℓ).symm i))).pow 2)
  exact (Real.continuous_exp.comp
    (((h₁.const_mul ((1-q)/3)).add (h₂.const_mul ((2*q-1)/18))).const_mul (-W))).measurable.ennreal_ofReal

def quadraticRingGaussianIncrementLaw (q W : ℝ) (k : ℕ) : ProbabilityMeasure (RingIncrements (k+1)) :=
  let μ := quadraticRingReferenceGaussian q W (k+1)
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  observationLaw μ (measurable_fst.comp (addRingMeanEquiv k).symm.continuous.measurable)

set_option maxHeartbeats 7200000 in
theorem exists_quadraticRingGaussianIncrementLaw_eq_density {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (k : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))) =
        c • (pinnedIncrementMeasure k).withDensity (quadraticRingIncrementWeight q W) := by
  let V := EuclideanSpace ℝ (Fin (k+1))
  let X := RingIncrements (k+1)
  let e := addRingMeanEquiv k
  let μ := quadraticRingReferenceGaussian q W (k+1)
  let α := pinnedIncrementMeasure k
  let β := (volume : Measure ℝ)
  let M := (volume : Measure V).map e.symm
  let _ : IsAddHaarMeasure M := e.symm.isAddHaarMeasure_map volume
  let b₀ : ℝ≥0 := addHaarScalarFactor M (α.prod β)
  have hb₀ : 0 < b₀ := addHaarScalarFactor_pos_of_isAddHaarMeasure M (α.prod β)
  have hM : M = b₀ • α.prod β := isAddLeftInvariant_eq_smul M (α.prod β)
  have hT : MeasurePreserving e.symm (volume : Measure V) ((b₀ : ℝ≥0∞) • (α.prod β)) :=
    ⟨e.symm.continuous.measurable,hM⟩
  obtain ⟨C,hC,hμ⟩ := exists_quadraticRingReferenceGaussian_eq_density hq hδ hδ' hBulk hW (k+1)
  let r := W*((1-q)/3)*((k+1:ℕ):ℝ)
  have hr : 0 < r := by
    unfold r
    have h : 0 < 1-q := by linarith
    positivity
  let f : X → ℝ≥0∞ := quadraticRingIncrementWeight q W
  let g (u : ℝ) := ENNReal.ofReal (Real.exp (-r*u^2))
  let w (p : X × ℝ) := ENNReal.ofReal C*(f p.1*g p.2)
  have hf : Measurable f := measurable_quadraticRingIncrementWeight q W (k+1)
  have hg : Measurable g := by unfold g; fun_prop
  have hw : Measurable w := measurable_const.mul ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  have he (p : X × ℝ) :
      w p = ENNReal.ofReal (C*Real.exp (-W*quadraticRingEnergy q (e p).ofLp)) := by
    have hP : (e p).ofLp = fun i ↦ p.1.val i+p.2 := rfl
    rw [hP,quadraticRingEnergy_add_constant,show -W*(quadraticRingEnergy q p.1.val+
      (1-q)/3*((k+1:ℕ):ℝ)*p.2^2) = -W*quadraticRingEnergy q p.1.val+ -r*p.2^2 by unfold r; ring,
      Real.exp_add]
    unfold w f g quadraticRingIncrementWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul hC.le]
  have he' : (fun x : V ↦ ENNReal.ofReal (C*Real.exp (-W*quadraticRingEnergy q x.ofLp))) =
      w ∘ e.symm := by
    funext x
    change _ = w (e.symm x)
    rw [he,e.apply_symm_apply]
  have hProd : μ.map e.symm = ((b₀ : ℝ≥0∞)*ENNReal.ofReal C) •
      ((α.withDensity f).prod (β.withDensity g)) := by
    change (quadraticRingReferenceGaussian q W (k+1)).map e.symm = _
    rw [hμ,he',map_withDensity_comp_of_measurePreserving hT hw,withDensity_smul_measure]
    change (b₀ : ℝ≥0∞) • (α.prod β).withDensity (ENNReal.ofReal C • fun p ↦ f p.1*g p.2) = _
    have hfg : Measurable (fun p : X × ℝ ↦ f p.1*g p.2) :=
      (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    rw [withDensity_smul _ hfg,← prod_withDensity hf hg,smul_smul]
  have hG : (β.withDensity g) univ = ENNReal.ofReal (Real.sqrt (Real.pi/r)) := by
    unfold β g
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hr)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),integral_gaussian]
  have hZ : 0 < Real.sqrt (Real.pi/r) := by positivity
  let b := (b₀ : ℝ≥0∞)*ENNReal.ofReal C*ENNReal.ofReal (Real.sqrt (Real.pi/r))
  refine ⟨b,?_,?_,?_⟩
  · unfold b
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hb₀.ne') (ENNReal.ofReal_ne_zero_iff.mpr hC))
      (ENNReal.ofReal_ne_zero_iff.mpr hZ)
  · unfold b
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top).ne
  · change μ.map (Prod.fst ∘ e.symm) = b • α.withDensity f
    rw [← Measure.map_map measurable_fst e.symm.continuous.measurable,hProd,
      Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,hG,smul_smul]

end NHBandPoisson
