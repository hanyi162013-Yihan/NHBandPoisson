module

public import NHBandPoisson.CrossoverSmoothedLogarithmicGaussian
public import NHBandPoisson.CrossoverDiskKernelVariance

/-! Positivity of the smoothed logarithmic kernel follows by integrating
positive Gaussian difference energies over time and the angular shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set

namespace NHBandPoisson

private def swapMiddle (A B C : Type*) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    (A × B) × C ≃ᵐ (A × C) × B :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl A).prodCongr
    (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)) |>.trans MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_swapMiddle {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C) [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (swapMiddle A B C) ((μ.prod ν).prod ξ) ((μ.prod ξ).prod ν) :=
  (measurePreserving_prodAssoc μ ξ ν).symm.comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ:=ν) (ν:=ξ))).comp
      (measurePreserving_prodAssoc μ ν ξ))

private def interlaceProduct (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  MeasurableEquiv.prodAssoc.symm.trans ((swapMiddle A B C).prodCongr (MeasurableEquiv.refl D)) |>.trans
    MeasurableEquiv.prodAssoc

private theorem measurePreserving_interlaceProduct {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C) (κ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite κ] :
    MeasurePreserving (interlaceProduct A B C D) ((μ.prod ν).prod (ξ.prod κ)) ((μ.prod ξ).prod (ν.prod κ)) :=
  (measurePreserving_prodAssoc (μ.prod ξ) ν κ).comp
    (((measurePreserving_swapMiddle μ ν ξ).prod (MeasurePreserving.id κ)).comp
      (measurePreserving_prodAssoc (μ.prod ν) ξ κ).symm)

/-- The smoothed logarithmic disk kernel has nonnegative energy for
bounded real densities on finite measures of bounded support. -/
theorem integral_crossoverSmoothedLogarithmicDiskDensity_quadratic_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (x : Ω→ℂ) (hx : Measurable x) (w : Ω→ℝ) (hw : Measurable w)
    {A B : ℝ} (hX : ∀ i,‖x i‖≤A) (hB : 0≤B) (hW : ∀ i,‖w i‖≤B) :
    0≤∫ p : Ω × Ω,(w p.1*w p.2)*(crossoverSmoothedLogarithmicDiskDensity r δ (x p.1-x p.2)).toReal
      ∂μ.prod μ := by
  let η := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure η := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let ρ := crossoverCircleProbability r
  let τ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := μ.prod μ
  let I := Ω × Ω
  let Λ := (ν.prod η).prod ρ
  let a (p : (I × ℂ) × ℂ) := p.2
  let z (p : (I × ℂ) × ℂ) := x p.1.1.1-x p.1.1.2+p.1.2
  have hz : Measurable z := ((hx.comp measurable_fst.fst.fst).sub
    (hx.comp measurable_fst.fst.snd)).add measurable_fst.snd
  have hSup : ∀ᵐ p ∂Λ,‖z p‖+‖a p‖≤2*A+δ+r := by
    have hη := (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=η)).ae
      (ae_norm_le_crossoverArcUniformDiskShift δ)
    have hη' := (Measure.quasiMeasurePreserving_fst (μ:=ν.prod η) (ν:=ρ)).ae hη
    have hρ := (Measure.quasiMeasurePreserving_snd (μ:=ν.prod η) (ν:=ρ)).ae
      (ae_mem_sphere_crossoverCircleProbability r)
    filter_upwards [hη',hρ] with p hUp hAngle
    change ‖p.1.2‖≤δ at hUp
    change p.2∈sphere (0:ℂ) |r| at hAngle
    have hA : ‖p.2‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_pos hr] using hAngle
    change ‖x p.1.1.1-x p.1.1.2+p.1.2‖+‖p.2‖≤_
    linarith only [norm_add_le (x p.1.1.1-x p.1.1.2) p.1.2,
      norm_sub_le (x p.1.1.1) (x p.1.1.2),hX p.1.1.1,hX p.1.1.2,hUp,hA]
  let L := ℝ × (((I × ℂ) × ℂ) × ℂ)
  let T := τ.prod (Λ.prod η)
  let F (p : L) := crossoverPlaneGaussianSymmetricDifference p.1 (a p.2.1) (z p.2.1+p.2.2)/p.1
  have hF : Integrable F T := integrable_crossoverPlaneGaussianSymmetricDifference_diskShift_prod
    Λ hδ a z measurable_snd hz hSup
  let G (p : L) := (w p.2.1.1.1.1*w p.2.1.1.1.2)*
    (crossoverPlaneGaussianSymmetricDifference p.1 (a p.2.1) (z p.2.1-p.2.2)/p.1)
  let eNeg : L ≃ᵐ L := (MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl ((I × ℂ) × ℂ)).prodCongr (MeasurableEquiv.neg ℂ))
  have heNeg : MeasurePreserving eNeg T T :=
    (MeasurePreserving.id τ).prod ((MeasurePreserving.id Λ).prod
      (measurePreserving_neg_crossoverArcUniformDiskShift δ))
  have hFN : Integrable (fun p : L ↦ F (eNeg p)) T := heNeg.integrable_comp_of_integrable hF
  have hGm : Measurable G := by
    let J (p : ℝ × (ℂ × ℂ)) := crossoverPlaneGaussianSymmetricDifference p.1 p.2.1 p.2.2/p.1
    have hJ : Measurable J := by
      unfold J crossoverPlaneGaussianSymmetricDifference crossoverPlaneGaussian
      fun_prop
    have hPair : Measurable (fun p : L ↦ (p.2.1.1.1:I)) := measurable_snd.fst.fst.fst
    have hp : Measurable (fun p : L ↦ (p.1,(a p.2.1,z p.2.1-p.2.2))) :=
      measurable_fst.prodMk (measurable_snd.fst.snd.prodMk ((hz.comp measurable_snd.fst).sub measurable_snd.snd))
    exact ((hw.comp hPair.fst).mul (hw.comp hPair.snd)).mul (hJ.comp hp)
  have hG : Integrable G T := (hFN.norm.const_mul (B^2)).mono' hGm.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    change ‖G p‖≤B^2*‖F (eNeg p)‖
    unfold G
    rw [norm_mul,norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hW _) (hW _) (norm_nonneg _) hB) (norm_nonneg _))
  let P := ((((ν.prod η).prod η).prod ρ).prod τ)
  let e : ((((I × ℂ) × ℂ) × ℂ) × ℝ) ≃ᵐ L := MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.refl ℝ).prodCongr (swapMiddle (I × ℂ) ℂ ℂ))
  have he : MeasurePreserving e P T :=
    ((MeasurePreserving.id τ).prod (measurePreserving_swapMiddle (ν.prod η) η ρ)).comp
      (Measure.measurePreserving_swap (μ:=((ν.prod η).prod η).prod ρ) (ν:=τ))
  let Q := (τ.prod ρ).prod ((μ.prod η).prod (μ.prod η))
  let e₁ : (ℝ × ℂ) × ((Ω × ℂ) × (Ω × ℂ)) ≃ᵐ L :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr
      (((MeasurableEquiv.refl ℂ).prodCongr (interlaceProduct Ω ℂ Ω ℂ)).trans
        (MeasurableEquiv.prodComm.trans
          ((MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl ℂ)).trans
            (swapMiddle (I × ℂ) ℂ ℂ)))))
  have he₁ : MeasurePreserving e₁ Q T :=
    ((MeasurePreserving.id τ).prod
      (((measurePreserving_swapMiddle (ν.prod η) η ρ).comp
        ((measurePreserving_prodAssoc ν η η).symm.prod (MeasurePreserving.id ρ))).comp
        ((Measure.measurePreserving_swap (μ:=ρ) (ν:=ν.prod (η.prod η))).comp
          ((MeasurePreserving.id ρ).prod (measurePreserving_interlaceProduct μ η μ η))))).comp
      (measurePreserving_prodAssoc τ ρ ((μ.prod η).prod (μ.prod η)))
  have hGP : Integrable (fun p ↦ G (e p)) P := he.integrable_comp_of_integrable hG
  have hGQ : Integrable (fun p ↦ G (e₁ p)) Q := he₁.integrable_comp_of_integrable hG
  have hSame : (∫ p,G (e p) ∂P)=(∫ p,G (e₁ p) ∂Q) :=
    (he.integral_comp e.measurableEmbedding G).trans (he₁.integral_comp e₁.measurableEmbedding G).symm
  have hPos : 0≤∫ p,G (e₁ p) ∂Q := by
    rw [integral_prod _ hGQ,integral_prod _ hGQ.integral_prod_left]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply integral_nonneg
    intro b
    let x' (p : Ω × ℂ) := x p.1+p.2
    let w' (p : Ω × ℂ) := w p.1
    have hPoint (p : (Ω × ℂ) × (Ω × ℂ)) :
        G (e₁ ((t,b),p))=(w' p.1*w' p.2)*crossoverPlaneGaussianSymmetricDifference t b (x' p.1-x' p.2)/t := by
      change (w p.1.1*w p.2.1)*(crossoverPlaneGaussianSymmetricDifference t b
        (x p.1.1-x p.2.1+p.1.2-p.2.2)/t)=_
      rw [show x p.1.1-x p.2.1+p.1.2-p.2.2=x' p.1-x' p.2 by dsimp only [x']; abel]
      ring
    change 0≤∫ p,G (e₁ ((t,b),p)) ∂(μ.prod η).prod (μ.prod η)
    simp_rw [hPoint]
    rw [integral_div]
    apply div_nonneg _ ht.le
    exact integral_crossoverPlaneGaussianSymmetricDifference_quadratic_nonneg
      (μ.prod η) ht b x' ((hx.comp measurable_fst).add measurable_snd)
      w' (hw.comp measurable_fst) hB (fun p ↦ hW p.1)
  have hRead : (∫ p,G (e p) ∂P)=
      ∫ p : I,(w p.1*w p.2)*∫ u,(∫ v,(∫ b,(∫ t in Ioi (0:ℝ),
        crossoverPlaneGaussianSymmetricDifference t b (x p.1-x p.2+u-v)/t) ∂ρ) ∂η) ∂η ∂ν := by
    rw [integral_prod _ hGP,integral_prod _ hGP.integral_prod_left,
      integral_prod _ hGP.integral_prod_left.integral_prod_left,
      integral_prod _ hGP.integral_prod_left.integral_prod_left.integral_prod_left]
    apply integral_congr_ae
    filter_upwards with p
    change (∫ u,(∫ v,(∫ b,(∫ t,(w p.1*w p.2)*
      (crossoverPlaneGaussianSymmetricDifference t b (x p.1-x p.2+u-v)/t) ∂τ) ∂ρ) ∂η) ∂η)=_
    simp_rw [integral_const_mul]
    rfl
  have hK (p : I) : (crossoverSmoothedLogarithmicDiskDensity r δ (x p.1-x p.2)).toReal=
      (Real.pi*r^2)⁻¹*∫ u,(∫ v,(∫ b,(∫ t in Ioi (0:ℝ),
        crossoverPlaneGaussianSymmetricDifference t b (x p.1-x p.2+u-v)/t) ∂ρ) ∂η) ∂η :=
    crossoverSmoothedLogarithmicDiskDensity_toReal_eq_integrated_gaussian hr hδ _
  have hNonneg := mul_nonneg (inv_nonneg.mpr (by positivity : 0≤Real.pi*r^2)) (hSame ▸ hPos)
  rw [hRead,← integral_const_mul] at hNonneg
  change 0≤∫ p : I,(w p.1*w p.2)*(crossoverSmoothedLogarithmicDiskDensity r δ (x p.1-x p.2)).toReal ∂ν
  refine le_trans hNonneg (le_of_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_)))
  dsimp only
  rw [hK]
  ring

end NHBandPoisson
