module

public import NHBandPoisson.CrossoverRankOneCofactorLaw

/-! The conditional squared block velocity is bounded by the positive
cofactor measure of the omitted block. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ENNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "σ₀" => (6*(((1+k:ℕ):ℝ≥0)))⁻¹

def crossoverRankOneCenterBlockBorder (g : Fin (l+1)→ℂ) (u : U) (x : Y) : ℂ :=
  crossoverRankOneCenterBorder d q u (fun i ↦ g (d i).1*u.val i (Sum.inl 0)) x

theorem measurable_crossoverRankOneCenterBlockBorder (g : Fin (l+1)→ℂ) :
    Measurable (fun p : U×Y ↦ crossoverRankOneCenterBlockBorder d q g p.1 p.2) := by
  let A (p : U×Y) := crossoverRankOneRegressedMatrix d q 0 p.1 p.2
  let U₀ (p : U×Y) := p.1.val
  let r (p : U×Y) (i : R) := g (d i).1*U₀ p i (Sum.inl 0)
  have hA : Measurable A := measurable_crossoverRankOneRegressedMatrix_at_pin d q 0
  have hU₀ : Measurable U₀ := continuous_subtype_val.measurable.comp measurable_fst
  have hA' : Measurable (fun p : U×Y ↦ A p*U₀ p) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ hA.eval_matrix.mul hU₀.eval_matrix
  have hB : Measurable (fun p : U×Y ↦ (A p*U₀ p).updateCol (Sum.inl 0) (r p)) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases h : j=Sum.inl 0
    · subst j
      simp only [Matrix.updateCol_self]
      exact hU₀.eval_matrix.const_mul _
    · simpa only [Matrix.updateCol_ne h] using hA'.eval_matrix (i:=i) (j:=j)
  exact (continuous_id.matrix_det.measurable).comp hB

theorem lintegral_sq_crossoverRankOneCenterBlockBorder (σ : ℝ≥0) (u : U) (g : Fin (l+1)→ℂ) :
    (∫⁻ x : Y,ENNReal.ofReal (‖crossoverRankOneCenterBlockBorder d q g u x‖^2)
        ∂schurFlagRegressionSampleLaw S q σ) =
      ∑ i : R,crossoverRankOneOmittedRowMass d q σ u i*ENNReal.ofReal (‖g (d i).1‖^2) := by
  let X := crossoverRankOneCenterBlockBorder d q g u
  let W (i : R) := ‖u.val i (Sum.inl 0)‖^2*crossoverRankOneCenterCofactorWeight d q σ u i
  let ν := schurFlagRegressionSampleLaw S q σ
  have hW (i : R) : 0≤W i :=
    mul_nonneg (sq_nonneg _) (crossoverRankOneCenterCofactorWeight_nonneg d q σ u i)
  have h := integral_crossoverRankOneCenterBlockBorder_mul_conj d q σ u g g
  change (∫ x : Y,X x *conj (X x) ∂ν)=
    ∑ i : R,g (d i).1*conj (g (d i).1)*(W i:ℂ) at h
  simp only [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sum] at h
  rw [integral_complex_ofReal] at h
  have hReal := Complex.ofReal_injective h
  have hI : Integrable (fun x : Y ↦ ‖X x‖^2) ν :=
    integrable_sq_norm_crossoverRankOneCenterBorder d q σ u _
  change (∫⁻ x : Y,ENNReal.ofReal (‖X x‖^2) ∂ν)=_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _),
    hReal,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (hW i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  rfl

def crossoverRankOneCenterVelocity (g : Fin (l+1)→ℂ) (p : U×Y) : ℂ :=
  crossoverRankOneCenterBlockBorder d q g p.1 p.2 /
    crossoverRankOneCenterBlockBorder d q (fun _ ↦ 1) p.1 p.2

theorem measurable_crossoverRankOneCenterVelocity (g : Fin (l+1)→ℂ) :
    Measurable (crossoverRankOneCenterVelocity d q g) :=
  (measurable_crossoverRankOneCenterBlockBorder d q g).div
    (measurable_crossoverRankOneCenterBlockBorder d q (fun _ ↦ 1))

private theorem crossoverRankOneCenterVelocity_pinWeight_le (g : Fin (l+1)→ℂ) (p : U×Y) :
    ENNReal.ofReal (‖crossoverRankOnePinnedDet d q 0 0 p‖^2) *
      ENNReal.ofReal (‖crossoverRankOneCenterVelocity d q g p‖^2) ≤
      ENNReal.ofReal (‖crossoverRankOneCenterBlockBorder d q g p.1 p.2‖^2) := by
  let A := crossoverRankOneCenterBlockBorder d q g p.1 p.2
  let D := crossoverRankOneCenterBlockBorder d q (fun _ ↦ 1) p.1 p.2
  have hD : ‖D‖=‖crossoverRankOnePinnedDet d q 0 0 p‖ := by
    rcases p with ⟨u,x⟩
    have hc : (fun i : R ↦ u.val i (Sum.inl 0))=u.val.col (Sum.inl 0) := rfl
    simp only [D,crossoverRankOneCenterBlockBorder,one_mul]
    rw [hc]
    exact norm_crossoverRankOneCenterBorder_unit d q u x
  change ENNReal.ofReal (‖crossoverRankOnePinnedDet d q 0 0 p‖^2) *
    ENNReal.ofReal (‖A/D‖^2) ≤ ENNReal.ofReal (‖A‖^2)
  rw [← hD]
  by_cases h : D=0
  · simp [h]
  · rw [← ENNReal.ofReal_mul (sq_nonneg ‖D‖),norm_div,div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]

set_option maxHeartbeats 1600000 in
theorem lintegral_crossoverRankOneCenterVelocity_sq_le {w : U→ℝ≥0∞} (hw : Measurable w)
    (g : Fin (l+1)→ℂ) :
    (∫⁻ p : U×Y,w p.1*ENNReal.ofReal (‖crossoverRankOneCenterVelocity d q g p‖^2)
      ∂crossoverRankOneComplementPalmMeasure d q 0) ≤
    ∫⁻ p : U×R,w p.1*ENNReal.ofReal (‖g (d p.2).1‖^2) ∂crossoverRankOneCenterCofactorLaw d q := by
  let F (p : U×Y) := ENNReal.ofReal (‖crossoverRankOnePinnedDet d q 0 0 p‖^2)
  let V (p : U×Y) := ENNReal.ofReal (‖crossoverRankOneCenterVelocity d q g p‖^2)
  let B (p : U×Y) := ENNReal.ofReal (‖crossoverRankOneCenterBlockBorder d q g p.1 p.2‖^2)
  let G (p : U×R) := w p.1*ENNReal.ofReal (‖g (d p.2).1‖^2)
  have hF : Measurable F :=
    ((measurable_crossoverRankOnePinnedDet d q 0 0).norm.pow_const (2:ℕ)).ennreal_ofReal
  have hV : Measurable V :=
    ((measurable_crossoverRankOneCenterVelocity d q g).norm.pow_const (2:ℕ)).ennreal_ofReal
  have hB : Measurable B :=
    ((measurable_crossoverRankOneCenterBlockBorder d q g).norm.pow_const (2:ℕ)).ennreal_ofReal
  have hG : Measurable G := (hw.comp measurable_fst).mul
    ((measurable_of_countable (fun i : R ↦ ENNReal.ofReal (‖g (d i).1‖^2))).comp measurable_snd)
  change (∫⁻ p : U×Y,w p.1*V p ∂crossoverRankOneComplementPalmMeasure d q 0) ≤ ∫⁻ p,G p ∂_
  unfold crossoverRankOneComplementPalmMeasure
  rw [lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (g:=fun p : U×Y ↦ w p.1*V p) hF
      ((hw.comp measurable_fst).mul hV),lintegral_crossoverRankOneCenterCofactorLaw d q hG]
  apply mul_le_mul' le_rfl
  have hM : (∫⁻ p : U×Y,F p*(w p.1*V p) ∂crossoverRankOneHaarPinMeasure d q 0) ≤
      (∫⁻ p : U×Y,w p.1*B p ∂crossoverRankOneHaarPinMeasure d q 0) := by
    apply lintegral_mono
    intro p
    change F p*(w p.1*V p)≤w p.1*B p
    rw [← mul_assoc,mul_comm (F p) (w p.1),mul_assoc]
    exact mul_le_mul' le_rfl (crossoverRankOneCenterVelocity_pinWeight_le d q g p)
  refine hM.trans_eq ?_
  rw [lintegral_crossoverRankOneHaarPinMeasure_eq d q 0
    (g:=fun p : U×Y ↦ w p.1*B p) ((hw.comp measurable_fst).mul hB)]
  congr 1
  apply lintegral_congr
  intro u
  have hBu : Measurable (fun x : Y ↦ B (u,x)) :=
    hB.comp ((measurable_const (a:=u)).prodMk measurable_id)
  change crossoverRankOnePinConstraint d q 0 u*(∫⁻ x : Y,w u*B (u,x)
    ∂schurFlagRegressionSampleLaw S q σ₀) =
      crossoverRankOnePinConstraint d q 0 u*(∑ i,crossoverRankOneOmittedRowMass d q σ₀ u i*G (u,i))
  rw [lintegral_const_mul _ hBu]
  have hS : (∫⁻ x : Y,B (u,x) ∂schurFlagRegressionSampleLaw S q σ₀)=_ :=
    lintegral_sq_crossoverRankOneCenterBlockBorder d q σ₀ u g
  rw [hS,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by unfold G; ac_rfl

theorem lintegral_crossoverRankOneCenterVelocity_product_le {w : U→ℝ≥0∞} (hw : Measurable w)
    (g b : Fin (l+1)→ℂ) :
    (∫⁻ p : U×Y,w p.1*ENNReal.ofReal
      ‖crossoverRankOneCenterVelocity d q g p*crossoverRankOneCenterVelocity d q b p‖
      ∂crossoverRankOneComplementPalmMeasure d q 0) ≤
    ((∫⁻ p : U×R,w p.1*ENNReal.ofReal (‖g (d p.2).1‖^2)
      ∂crossoverRankOneCenterCofactorLaw d q)^(1/2:ℝ)) *
    ((∫⁻ p : U×R,w p.1*ENNReal.ofReal (‖b (d p.2).1‖^2)
      ∂crossoverRankOneCenterCofactorLaw d q)^(1/2:ℝ)) := by
  let μ := crossoverRankOneComplementPalmMeasure d q 0
  let W (p : U×Y) := w p.1
  let H (g : Fin (l+1)→ℂ) (p : U×Y) :=
    ENNReal.ofReal ‖crossoverRankOneCenterVelocity d q g p‖
  have hW : Measurable W := hw.comp measurable_fst
  have hH (g : Fin (l+1)→ℂ) : Measurable (H g) :=
    (measurable_crossoverRankOneCenterVelocity d q g).norm.ennreal_ofReal
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity W) h₂
    (hH g).aemeasurable (hH b).aemeasurable
  have hSq (g : Fin (l+1)→ℂ) :
      (∫⁻ p : U×Y,(H g p)^(2:ℝ) ∂μ.withDensity W) ≤
      ∫⁻ p : U×R,w p.1*ENNReal.ofReal (‖g (d p.2).1‖^2)
        ∂crossoverRankOneCenterCofactorLaw d q := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (g:=fun p ↦ (H g p)^(2:ℝ)) hW
      ((hH g).pow_const _)]
    simp only [H,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2),Real.rpow_two]
    simpa only [W,μ,Pi.mul_apply] using lintegral_crossoverRankOneCenterVelocity_sq_le d q hw g
  rw [lintegral_withDensity_eq_lintegral_mul _ hW ((hH g).mul (hH b))] at hCS
  simp only [Pi.mul_apply,H,← ENNReal.ofReal_mul (norm_nonneg _),← norm_mul] at hCS
  refine hCS.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (hSq g) (by norm_num))
    (ENNReal.rpow_le_rpow (hSq b) (by norm_num)))

end NHBandPoisson
