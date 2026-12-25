module

public import NHBandPoisson.CrossoverArcGaussianCampbell
public import NHBandPoisson.CrossoverArcSimpleRootSum
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! The arc-pencil root sum of the actual ensemble disintegrates against
planar area using the independent diagonal shift. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

def crossoverArcSimpleRootShiftEquiv (p : ℂ[X]) (t : ℂ) :
    crossoverArcSimpleRoots p≃crossoverArcSimpleRoots (p.comp (X+Polynomial.C (-t))) := by
  have h (u : ℂ) : u+t∈crossoverArcSimpleRoots (p.comp (X+Polynomial.C (-t))) ↔
      u∈crossoverArcSimpleRoots p := by
    simp [crossoverArcSimpleRoots,Polynomial.derivative_comp,Polynomial.eval_comp,add_assoc]
  exact (Equiv.addRight t).subtypeEquiv (fun u ↦ (h u).symm)

theorem lintegral_crossoverRingArcRootSum_campbell {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    (F : BandMatrix W l × ℂ→ℝ≥0∞) (hF : Measurable F) :
    let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
    let ν := crossoverArcCenteredMatrixLaw W arc
    let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
    (∫⁻ A, (∑' u : crossoverArcSimpleRoots (p A),F (A,u)) ∂matrixLaw W l)=
      ∫⁻ u,∫⁻ A,(∑' r : crossoverArcSimpleRoots (p A),
        circularGaussianDensity σ (u-r)*F (crossoverArcAddGaussianShift arc (ε*(u-r),A),u)) ∂ν := by
  classical
  intro p ν σ
  let hBorel : BorelSpace (BandMatrix W l) := inferInstanceAs (BorelSpace (Site W l→Site W l→ℂ))
  let hBorelProd : BorelSpace (BandMatrix W l × ℂ) := inferInstance
  let M := BandMatrix W l
  let R (A : M) := crossoverArcSimpleRoots (p A)
  let τ := crossoverArcGaussianShiftVariance W arc
  let γ := circularGaussian τ
  let J (A : M) := ∑' u : R A,F (A,u)
  let B (A : M) (r u : ℂ) := F (crossoverArcAddGaussianShift arc (ε*(u-r),A),u)
  let C (x : M × ℂ) := ∑' r : R x.1,circularGaussianDensity σ (x.2-r)*B x.1 r x.2
  let H (x : ℂ × M) := J (crossoverArcAddGaussianShift arc x)
  have hJ : Measurable J := @measurable_crossoverArcSimpleRootSum (BandMatrix W l) _ _ _ _ _ _ hBorel p
    (analyticAt_eval_crossoverRingArcPencil_joint arc a ε) (fun z ↦ F (z.2,z.1))
      (hF.comp measurable_swap)
  have hH : Measurable H := hJ.comp (continuous_crossoverArcAddGaussianShift arc).measurable
  have hσ : 0<σ := mul_pos (crossoverArcGaussianShiftVariance_pos arc hW hArc)
    (pow_pos (nnnorm_pos.mpr (inv_ne_zero hε)) _)
  have hC : Measurable C := by
    let L : ℂ × (M × ℂ)→L[ℂ] ℂ × M :=
      (ContinuousLinearMap.fst ℂ ℂ (M × ℂ)).prod
        ((ContinuousLinearMap.fst ℂ M ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (M × ℂ)))
    have ha (z : ℂ × (M × ℂ)) :
        AnalyticAt ℂ (fun x : ℂ × (M × ℂ) ↦ (p x.2.1).eval x.1) z :=
      (analyticAt_eval_crossoverRingArcPencil_joint arc a ε (L z)).comp (L.analyticAt z)
    have hM₁ : Measurable (fun x : ℂ × (M × ℂ) ↦ x.2.2-x.1) :=
      (measurable_snd.comp measurable_snd).sub measurable_fst
    have hM₂ : Measurable (fun x : ℂ × (M × ℂ) ↦ (ε*(x.2.2-x.1),x.2.1)) :=
      (measurable_const.mul hM₁).prodMk (measurable_fst.comp measurable_snd)
    have hB : Measurable (fun x : ℂ × (M × ℂ) ↦ B x.2.1 x.1 x.2.2) := hF.comp
      (((continuous_crossoverArcAddGaussianShift arc).measurable.comp hM₂).prodMk
        (measurable_snd.comp measurable_snd))
    exact @measurable_crossoverArcSimpleRootSum (BandMatrix W l × ℂ) _ _ _ _ _ _ hBorelProd
      (fun x ↦ p x.1) ha _
      (((measurable_circularGaussianDensity σ).comp hM₁).mul hB)
  have hFixed (A : M) : (∫⁻ s,H (s,A) ∂γ)=∫⁻ u,C (A,u) := by
    let : Finite (R A) := (finite_crossoverArcSimpleRoots (p A)).to_subtype
    let : Fintype (R A) := Fintype.ofFinite _
    let G (v : ℂ × ℂ) := B A v.1 v.2
    have hG : Measurable G := hF.comp
      ((((continuous_crossoverArcAddGaussianShift arc).measurable).comp
        ((measurable_const.mul (measurable_snd.sub measurable_fst)).prodMk (measurable_const (a:=A)))).prodMk
        measurable_snd)
    have hH' (s : ℂ) : H (s,A)=∑ r : R A,G (r,r+s/ε) := by
      have hTrans := crossoverRingArcPencilPolynomial_translate_shift arc A a hε s
      change (∑' u : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc
        (crossoverArcAddGaussianShift arc (s,A)) a ε),F (crossoverArcAddGaussianShift arc (s,A),u))=_
      rw [hTrans,neg_div]
      let e := crossoverArcSimpleRootShiftEquiv (p A) (s/ε)
      calc
        _ = ∑' r : R A,F (crossoverArcAddGaussianShift arc (s,A),e r) :=
          (e.tsum_eq (fun u ↦ F (crossoverArcAddGaussianShift arc (s,A),u))).symm
        _ = ∑' r : R A,G (r,r+s/ε) := by
          apply tsum_congr
          intro r
          have he : (e r : ℂ)=r+s/ε := rfl
          have hEq : ε*((r:ℂ)+s/ε-(r:ℂ))=s := by
            rw [add_sub_cancel_left,div_eq_mul_inv]
            field_simp [hε]
          simp only [he,G,B,hEq]
        _ = _ := tsum_fintype _
    have hC' (u : ℂ) : C (A,u)=∑ r : R A,circularGaussianDensity σ (u-r)*G (r,u) := by
      unfold C
      rw [tsum_fintype]
    let f (t : ℂ) := ∑ r : R A,G (r,r+t)
    have hf : Measurable f := Finset.measurable_fun_sum _ fun _ _ ↦
      hG.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have hDiv : Measurable (fun s : ℂ ↦ s/ε) := (continuous_id.div_const _).measurable
    simp_rw [hH',hC']
    change (∫⁻ s,f (s/ε) ∂γ)=_
    rw [← lintegral_map hf hDiv]
    unfold γ τ
    rw [map_crossoverArcShift_div]
    exact lintegral_crossoverArc_gaussian_translated_label_sum (fun z : R A ↦ z.val) hσ G hG
  change (∫⁻ A,J A ∂matrixLaw W l)=∫⁻ u,∫⁻ A,C (A,u) ∂ν
  rw [matrixLaw_eq_map_independent_crossoverArcShift arc hW hArc,
    lintegral_map hJ (continuous_crossoverArcAddGaussianShift arc).measurable]
  change (∫⁻ x,H x ∂γ.prod ν)=_
  rw [lintegral_prod_symm H hH.aemeasurable]
  simp_rw [hFixed]
  exact lintegral_lintegral_swap hC.aemeasurable

end NHBandPoisson
