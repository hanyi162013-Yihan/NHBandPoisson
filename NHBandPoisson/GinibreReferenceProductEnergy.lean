module

public import NHBandPoisson.GinibreRetainedMeasureTransfer
public import NHBandPoisson.GinibreScalarMomentJoin

/-! The three reference fields have additive energy on their product law.
The power estimate uses only their moments and subprobability masses. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

set_option maxHeartbeats 2600000 in
theorem lintegral_pow_ginibreReferenceProductEnergy_le
    (μ : Measure X) (ν : Measure Y) (ω : Measure Z) [SFinite μ] [SFinite ν] [SFinite ω]
    (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ y, 0≤g y) (hh₀ : ∀ z, 0≤h z)
    {d : ℝ} (hd : 0≤d) (p : ℕ) :
    let m := μ.prod (ν.prod ω)
    (∫⁻ x : X×Y×Z, ENNReal.ofReal ((f x.1+g x.2.1+h x.2.2+d)^p) ∂m)≤
      (ENNReal.ofReal ((2:ℝ)^p))^2 *
        ((∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ)+(∫⁻ y, ENNReal.ofReal ((g y)^p) ∂ν)+
          (∫⁻ z, ENNReal.ofReal ((h z)^p) ∂ω)+ENNReal.ofReal (d^p)) := by
  intro m
  let A (x : X×Y×Z) := f x.1
  let B (x : X×Y×Z) := g x.2.1
  let C (x : X×Y×Z) := h x.2.2
  let D (_ : X×Y×Z) := d
  let K := ENNReal.ofReal ((2:ℝ)^p)
  let I (j : X×Y×Z → ℝ) := ∫⁻ x, ENNReal.ofReal ((j x)^p) ∂m
  have hA : Measurable A := hf.comp measurable_fst
  have hB : Measurable B := hg.comp (measurable_fst.comp measurable_snd)
  have hC : Measurable C := hh.comp (measurable_snd.comp measurable_snd)
  have hD : Measurable D := measurable_const
  have hA₀ (x : X×Y×Z) : 0≤A x := hf₀ x.1
  have hB₀ (x : X×Y×Z) : 0≤B x := hg₀ x.2.1
  have hC₀ (x : X×Y×Z) : 0≤C x := hh₀ x.2.2
  have hD₀ (_ : X×Y×Z) : 0≤d := hd
  have hνω : (ν.prod ω) Set.univ≤1 := by
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    exact (mul_le_mul' hν hω).trans_eq (one_mul _)
  have hm : m Set.univ≤1 := by
    unfold m
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    exact (mul_le_mul' hμ hνω).trans_eq (one_mul _)
  have hAB : I (fun x ↦ A x+B x)≤K*(I A+I B) := lintegral_pow_add_ginibre_le m A B hA hB hA₀ hB₀ p
  have hCD : I (fun x ↦ C x+D x)≤K*(I C+I D) := lintegral_pow_add_ginibre_le m C D hC hD hC₀ hD₀ p
  have hI : I (fun x ↦ (A x+B x)+(C x+D x))≤K^2*(I A+I B+I C+I D) := by
    refine (lintegral_pow_add_ginibre_le m (fun x ↦ A x+B x) (fun x ↦ C x+D x) (hA.add hB) (hC.add hD)
      (fun x ↦ add_nonneg (hA₀ x) (hB₀ x)) (fun x ↦ add_nonneg (hC₀ x) (hD₀ x)) p).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add hAB hCD)).trans_eq ?_
    ring
  have hIA : I A≤∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ :=
    lintegral_fst_ginibre_prod_le μ (ν.prod ω) hνω _ (hf.pow_const _).ennreal_ofReal
  have hIB : I B≤∫⁻ y, ENNReal.ofReal ((g y)^p) ∂ν := by
    refine (lintegral_snd_ginibre_prod_le μ (ν.prod ω) hμ _ ?_).trans
      (lintegral_fst_ginibre_prod_le ν ω hω _ (hg.pow_const _).ennreal_ofReal)
    exact (hg.pow_const _).ennreal_ofReal.comp measurable_fst
  have hIC : I C≤∫⁻ z, ENNReal.ofReal ((h z)^p) ∂ω := by
    refine (lintegral_snd_ginibre_prod_le μ (ν.prod ω) hμ _ ?_).trans
      (lintegral_snd_ginibre_prod_le ν ω hν _ (hh.pow_const _).ennreal_ofReal)
    exact (hh.pow_const _).ennreal_ofReal.comp measurable_snd
  have hID : I D≤ENNReal.ofReal (d^p) := by
    unfold I D
    rw [lintegral_const]
    exact mul_le_of_le_one_right' hm
  simp only [I, A, B, C, D, add_assoc] at hI ⊢
  exact hI.trans (mul_le_mul' le_rfl (add_le_add hIA (add_le_add hIB (add_le_add hIC hID))))

set_option maxHeartbeats 2100000 in
theorem lintegral_exp_ginibreReferenceProductEnergy
    (μ : Measure X) (ν : Measure Y) (ω : Measure Z) [SFinite ν] [SFinite ω]
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (a d : ℝ) :
    (∫⁻ x : X×Y×Z, ENNReal.ofReal (Real.exp (a*(f x.1+g x.2.1+h x.2.2+d))) ∂μ.prod (ν.prod ω))=
      (∫⁻ x, ENNReal.ofReal (Real.exp (a*f x)) ∂μ)*
        ((∫⁻ y, ENNReal.ofReal (Real.exp (a*g y)) ∂ν)*
          ((∫⁻ z, ENNReal.ofReal (Real.exp (a*h z)) ∂ω)*ENNReal.ofReal (Real.exp (a*d)))) := by
  let F (x : X) := ENNReal.ofReal (Real.exp (a*f x))
  let G (y : Y) := ENNReal.ofReal (Real.exp (a*g y))
  let H (z : Z) := ENNReal.ofReal (Real.exp (a*h z))
  let D := ENNReal.ofReal (Real.exp (a*d))
  have hF : Measurable F := (Real.measurable_exp.comp (hf.const_mul _)).ennreal_ofReal
  have hG : Measurable G := (Real.measurable_exp.comp (hg.const_mul _)).ennreal_ofReal
  have hH : Measurable H := (Real.measurable_exp.comp (hh.const_mul _)).ennreal_ofReal
  have he (x : X×Y×Z) : ENNReal.ofReal (Real.exp (a*(f x.1+g x.2.1+h x.2.2+d)))=
      F x.1*(G x.2.1*(H x.2.2*D)) := by
    unfold F G H D
    rw [mul_add,mul_add,mul_add,Real.exp_add,Real.exp_add,Real.exp_add]
    simp only [ENNReal.ofReal_mul (Real.exp_nonneg _),mul_assoc]
  simp_rw [he]
  have hGD : Measurable (fun y : Y×Z ↦ G y.1*(H y.2*D)) :=
    (hG.comp measurable_fst).mul ((hH.comp measurable_snd).mul_const D)
  have hHD : Measurable (fun z ↦ H z*D) := hH.mul_const D
  rw [lintegral_prod_mul hF.aemeasurable hGD.aemeasurable,
    lintegral_prod_mul hG.aemeasurable hHD.aemeasurable,lintegral_mul_const _ hH]

end NHBandPoisson
