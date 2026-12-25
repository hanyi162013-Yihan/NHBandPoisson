module

public import NHBandPoisson.GinibreConeSimplexDisintegration

/-! The matrix beta-prime integral on the positive Hermitian cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreConeBetaWeight (a b : ℕ) (A B : M) : ℝ≥0∞ :=
  ENNReal.ofReal (A.det.re^a*B.det.re^b/(A+B).det.re^(a+b))

theorem measurable_ginibreConeBetaWeight (a b : ℕ) :
    Measurable (fun p : M × M ↦ ginibreConeBetaWeight a b p.1 p.2) := by
  let f (A : M) := A.det.re
  have hf : Continuous f := Complex.continuous_re.comp continuous_id.matrix_det
  have hEntry (i j : Fin k) : Measurable (fun A : M ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hAdd : Measurable (fun p : M × M ↦ p.1+p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact ((hEntry i j).comp measurable_fst).add ((hEntry i j).comp measurable_snd)
  exact (((hf.measurable.comp measurable_fst).pow_const a).mul
    ((hf.measurable.comp measurable_snd).pow_const b) |>.div
    ((hf.measurable.comp hAdd).pow_const (a+b))).ennreal_ofReal

theorem ginibreConeBetaWeight_congruence (a b : ℕ) {T : M} (hT : T.PosDef) (A B : M) :
    ginibreConeBetaWeight a b (T*A*Tᴴ) (T*B*Tᴴ) = ginibreConeBetaWeight a b A B := by
  have hSum : T*A*Tᴴ+T*B*Tᴴ=T*(A+B)*Tᴴ := by rw [Matrix.mul_add,Matrix.add_mul]
  let c := T.det.re^2
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.pos_iff.mp hT.det_pos).1.ne'
  unfold ginibreConeBetaWeight
  rw [hSum,det_re_posDef_congruence hT,det_re_posDef_congruence hT,det_re_posDef_congruence hT]
  change ENNReal.ofReal ((c*A.det.re)^a*(c*B.det.re)^b/(c*(A+B).det.re)^(a+b))=_
  rw [mul_pow,mul_pow,mul_pow,show (c^a*A.det.re^a)*(c^b*B.det.re^b) =
    c^(a+b)*(A.det.re^a*B.det.re^b) by rw [pow_add]; ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private theorem complexWishartConeWeight_mul_ginibreConeBetaWeight (a b : ℕ)
    {A B : M} (hA : A.PosDef) (hB : B.PosDef) :
    complexWishartConeWeight (a+b) (A+B)*ginibreConeBetaWeight a b A B =
      complexWishartConeWeight a A*complexWishartConeWeight b B := by
  have ha := (Complex.pos_iff.mp hA.det_pos).1
  have hb := (Complex.pos_iff.mp hB.det_pos).1
  have hs := (Complex.pos_iff.mp (hA.add hB).det_pos).1
  unfold complexWishartConeWeight ginibreConeBetaWeight
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    Matrix.trace_add,Complex.add_re,neg_add,Real.exp_add]
  congr 1
  field_simp [hs.ne']

set_option maxHeartbeats 2500000 in
theorem lintegral_ginibreConeBetaWeight (p r : ℕ) :
    (∫⁻ x : X, ginibreConeBetaWeight (k+p) (k+r) 1 (hermitianMatrixOfCoordinates x)
        ∂hermitianConeMeasure k) =
      (complexWishartDensityConstant k p)⁻¹ * (complexWishartDensityConstant k r)⁻¹ *
        complexWishartDensityConstant k (k+p+r) := by
  let a := k+p
  let b := k+r
  let μ := hermitianConeMeasure k
  let F (p : M × M) := ginibreConeBetaWeight a b p.1 p.2
  let pair (A : Fin 2 → M) : M × M := (A 0,A 1)
  let K := F ∘ pair
  let f (x : X) := complexWishartConeWeight a (hermitianMatrixOfCoordinates x)
  let g (x : X) := complexWishartConeWeight b (hermitianMatrixOfCoordinates x)
  let anchor (x : X) : M × M := (1,hermitianMatrixOfCoordinates x)
  let H := F ∘ anchor
  have hX := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hf : Measurable f := (measurable_complexWishartConeWeight k a).comp hX
  have hg : Measurable g := (measurable_complexWishartConeWeight k b).comp hX
  have hPair : Measurable pair := by
    change Measurable (fun A : Fin 2 → M ↦ (A 0,A 1))
    exact (measurable_pi_apply (0:Fin 2)).prodMk (measurable_pi_apply (1:Fin 2))
  have hF : Measurable F := measurable_ginibreConeBetaWeight a b
  have hK : Measurable K := hF.comp hPair
  have hAnchorMap : Measurable anchor := by
    change Measurable (fun x : X ↦ ((1:M),hermitianMatrixOfCoordinates x))
    exact (measurable_const : Measurable (fun _ : X ↦ (1:M))).prodMk hX
  have hH : Measurable H := hF.comp hAnchorMap
  have h := lintegral_hermitianConeField_anchor (a+b) 1 K hK
    (fun _ hT A _ ↦ ginibreConeBetaWeight_congruence a b hT (A 0) (A 1))
  have hI :
      (∫⁻ x : X, complexWishartConeWeight (a+b) (hermitianMatrixOfCoordinates x) ∂μ) =
        (complexWishartDensityConstant k (k+p+r))⁻¹ := by
    have he : a+b = k+(k+p+r) := by dsimp [a,b]; omega
    rw [he]
    exact lintegral_complexWishartConeWeight_eq_inv _ _
  have hAnchor :
      (∫⁻ ys : Fin 1 → X, K (anchoredConeField ys) ∂Measure.pi (fun _ : Fin 1 ↦ μ)) =
        ∫⁻ x : X, H x ∂μ := by
    rw [← (measurePreserving_funUnique μ (Fin 1)).lintegral_comp hH]
    rfl
  have hIntegrand :
      (fun xs : Fin 2 → X ↦ complexWishartConeWeight (a+b) (∑ i, hermitianMatrixOfCoordinates (xs i)) *
        K (fun i ↦ hermitianMatrixOfCoordinates (xs i))) =ᵐ[Measure.pi (fun _ : Fin 2 ↦ μ)]
      (fun xs ↦ f (xs 0)*g (xs 1)) := by
    filter_upwards [ae_hermitianConeMeasure_pi_posDef 2 k] with xs hxs
    rw [Fin.sum_univ_two]
    exact complexWishartConeWeight_mul_ginibreConeBetaWeight a b (hxs 0) (hxs 1)
  have hProd : (∫⁻ xs : Fin 2 → X, f (xs 0)*g (xs 1) ∂Measure.pi (fun _ : Fin 2 ↦ μ)) =
      (∫⁻ x, f x ∂μ)*(∫⁻ x, g x ∂μ) := by
    let e := @MeasurableEquiv.finTwoArrow X _
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin 2 ↦ μ)) (μ.prod μ) :=
      measurePreserving_finTwoArrow μ
    let F (v : X × X) := f v.1*g v.2
    have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    change (∫⁻ xs, F (e xs) ∂Measure.pi (fun _ : Fin 2 ↦ μ))=_
    rw [he.lintegral_comp hF]
    exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable
  rw [lintegral_congr_ae hIntegrand,hProd,hI,hAnchor] at h
  change ((∫⁻ x, f x ∂μ)*(∫⁻ x, g x ∂μ)) = (complexWishartDensityConstant k (k+p+r))⁻¹ *
    ∫⁻ x, H x ∂μ at h
  have hF : (∫⁻ x, f x ∂μ)=(complexWishartDensityConstant k p)⁻¹ :=
    lintegral_complexWishartConeWeight_eq_inv k p
  have hG : (∫⁻ x, g x ∂μ)=(complexWishartDensityConstant k r)⁻¹ :=
    lintegral_complexWishartConeWeight_eq_inv k r
  rw [hF,hG] at h
  let c := complexWishartDensityConstant k (k+p+r)
  have hc : c*c⁻¹=1 := ENNReal.mul_inv_cancel (complexWishartDensityConstant_ne_zero _ _)
    (complexWishartDensityConstant_ne_top _ _)
  have he := congrArg (fun t : ℝ≥0∞ ↦ c*t) h.symm
  change c*(c⁻¹*∫⁻ x, H x ∂μ) = _ at he
  rw [← mul_assoc,hc,one_mul,mul_comm c] at he
  exact he

end NHBandPoisson
