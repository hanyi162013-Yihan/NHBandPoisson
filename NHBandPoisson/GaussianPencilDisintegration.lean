module

public import NHBandPoisson.GaussianPencilRegression

/-! Disintegration of the two sampled rows used to form the pencil. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem map_gaussianRow_jointAction {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0) :
    (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (fun x ↦ (gaussianRowAction a x,x)) =
      ((circularGaussian (gaussianRowActionVariance σ a)).prod
        (Measure.pi (fun _ : J ↦ circularGaussian σ))).map
        (fun p : ℂ × (J → ℂ) ↦ (p.1, gaussianRowAtAction a p.1 p.2)) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let ν := circularGaussian (gaussianRowActionVariance σ a)
  apply Measure.ext_of_lintegral
  intro F hF
  have hT : Measurable (fun x : J → ℂ ↦ (gaussianRowAction a x,x)) :=
    (continuous_gaussianRowAction a).measurable.prodMk measurable_id
  have hQ : Measurable (fun p : ℂ × (J → ℂ) ↦ (p.1,gaussianRowAtAction a p.1 p.2)) :=
    measurable_fst.prodMk (continuous_gaussianRowAtAction a).measurable
  rw [lintegral_map hF hT, lintegral_map hF hQ]
  let G (p : ℂ × (J → ℂ)) := F (p.1,gaussianRowAtAction a p.1 p.2)
  have hG : Measurable G := hF.comp hQ
  change (∫⁻ x, F (gaussianRowAction a x,x) ∂μ) = ∫⁻ p, G p ∂ν.prod μ
  rw [lintegral_prod _ hG.aemeasurable]
  change (∫⁻ x, F (gaussianRowAction a x,x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) = _
  rw [lintegral_gaussianRowAction_regression hσ a ha hF]
  have hInner : Measurable (fun u ↦ ∫⁻ x, G (u,x) ∂μ) := hG.lintegral_prod_right'
  unfold ν
  rw [circularGaussian_eq_withDensity (gaussianRowActionVariance_pos hσ ha).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity _)
      hInner]
  rfl

omit [Fintype J] in
private theorem measurePreserving_action_pair_shuffle
    (μ : Measure (J → ℂ)) (ν : Measure ℂ) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p : (ℂ × (J → ℂ)) × (ℂ × (J → ℂ)) ↦
      ((p.1.1,p.2.1),(p.1.2,p.2.2))) ((ν.prod μ).prod (ν.prod μ)) ((ν.prod ν).prod (μ.prod μ)) := by
  let h₁ := measurePreserving_prodAssoc ν μ (ν.prod μ)
  let h₂ := (MeasurePreserving.id ν).prod (measurePreserving_prodAssoc μ ν μ).symm
  have hSwap : MeasurePreserving (Prod.swap : (J → ℂ) × ℂ → ℂ × (J → ℂ))
      (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  let h₃ := (MeasurePreserving.id ν).prod (hSwap.prod (MeasurePreserving.id μ))
  let h₄ := (MeasurePreserving.id ν).prod (measurePreserving_prodAssoc ν μ μ)
  let h₅ := (measurePreserving_prodAssoc ν ν (μ.prod μ)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Disintegrate both independent rows on their actions against the same
deterministic coefficient vector. -/
theorem lintegral_two_gaussianRows_actions {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0)
    {F : (ℂ × ℂ) × ((J → ℂ) × (J → ℂ)) → ℝ≥0∞} (hF : Measurable F) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    let ν := circularGaussian (gaussianRowActionVariance σ a)
    (∫⁻ p : (J → ℂ) × (J → ℂ), F ((gaussianRowAction a p.1,gaussianRowAction a p.2),p) ∂μ.prod μ) =
      ∫⁻ u : ℂ × ℂ, ∫⁻ q : (J → ℂ) × (J → ℂ),
        F (u,(gaussianRowAtAction a u.1 q.1,gaussianRowAtAction a u.2 q.2)) ∂μ.prod μ ∂ν.prod ν := by
  intro μ ν
  let T (x : J → ℂ) := (gaussianRowAction a x,x)
  let Q (p : ℂ × (J → ℂ)) := (p.1,gaussianRowAtAction a p.1 p.2)
  let S (p : (ℂ × (J → ℂ)) × (ℂ × (J → ℂ))) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  let G (p : (ℂ × ℂ) × ((J → ℂ) × (J → ℂ))) :=
    F (p.1,(gaussianRowAtAction a p.1.1 p.2.1,gaussianRowAtAction a p.1.2 p.2.2))
  have hT : Measurable T := (continuous_gaussianRowAction a).measurable.prodMk measurable_id
  have hQ : Measurable Q := measurable_fst.prodMk (continuous_gaussianRowAtAction a).measurable
  have hS : MeasurePreserving S ((ν.prod μ).prod (ν.prod μ)) ((ν.prod ν).prod (μ.prod μ)) :=
    measurePreserving_action_pair_shuffle μ ν
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (((continuous_gaussianRowAtAction a).measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      ((continuous_gaussianRowAtAction a).measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))))
  have hm := (hF.comp hS.measurable)
  have hMap : μ.map T = (ν.prod μ).map Q := map_gaussianRow_jointAction hσ a ha
  calc
    _ = ∫⁻ p, (F ∘ S) p ∂(μ.map T).prod (μ.map T) := by
      rw [Measure.map_prod_map _ _ hT hT, lintegral_map hm (hT.prodMap hT)]
      rfl
    _ = ∫⁻ p, G (S p) ∂(ν.prod μ).prod (ν.prod μ) := by
      rw [hMap, Measure.map_prod_map _ _ hQ hQ, lintegral_map hm (hQ.prodMap hQ)]
      rfl
    _ = ∫⁻ p, G p ∂(ν.prod ν).prod (μ.prod μ) := hS.lintegral_comp hG
    _ = _ := lintegral_prod _ hG.aemeasurable


/-- Coefficient of the physical spectral parameter in the normalized pencil. -/
noncomputable def pencilRowCoeff (z : ℂ) (u : ℂ × ℂ) : ℂ :=
  u.2/(pencilRowNorm (u.1-z) u.2 : ℂ)

noncomputable def pencilRowOtherCoeff (z : ℂ) (u : ℂ × ℂ) : ℂ :=
  -(u.1-z)/(pencilRowNorm (u.1-z) u.2 : ℂ)

theorem measurable_pencilRowCoeff (z : ℂ) : Measurable (pencilRowCoeff z) := by
  have h : Continuous (fun u : ℂ × ℂ ↦ (pencilRowNorm (u.1-z) u.2 : ℂ)) := by
    unfold pencilRowNorm
    fun_prop
  exact measurable_snd.div h.measurable

private theorem measurable_pencilRowOtherCoeff (z : ℂ) : Measurable (pencilRowOtherCoeff z) := by
  have h : Continuous (fun u : ℂ × ℂ ↦ (pencilRowNorm (u.1-z) u.2 : ℂ)) := by
    unfold pencilRowNorm
    fun_prop
  exact (measurable_fst.sub measurable_const).neg.div h.measurable

/-- The pencil coefficient and the pencil row obtained from two independent
Gaussian rows. -/
noncomputable def gaussianPencilRow (a : J → ℂ) (z : ℂ)
    (p : (J → ℂ) × (J → ℂ)) : ℂ × (J → ℂ) :=
  let u := (gaussianRowAction a p.1, gaussianRowAction a p.2)
  let c := pencilRowCoeff z u
  (c,c • p.1 + pencilRowOtherCoeff z u • p.2)

set_option maxHeartbeats 800000 in
/-- With both row actions frozen, the pencil row can be sampled from one
ordinary Gaussian residual at the action prescribed by its coefficient. -/
theorem lintegral_gaussianPencilRow {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0) (z : ℂ)
    {H : ℂ × (J → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    let ν := circularGaussian (gaussianRowActionVariance σ a)
    (∫⁻ p, H (gaussianPencilRow a z p) ∂μ.prod μ) =
      ∫⁻ u : ℂ × ℂ, ∫⁻ x, H (pencilRowCoeff z u,
        gaussianRowAtAction a (pencilRowCoeff z u * z) x) ∂μ ∂ν.prod ν := by
  intro μ ν
  let F (p : (ℂ × ℂ) × ((J → ℂ) × (J → ℂ))) :=
    H (pencilRowCoeff z p.1, pencilRowCoeff z p.1 • p.2.1 + pencilRowOtherCoeff z p.1 • p.2.2)
  have hc : Measurable (pencilRowCoeff z) := measurable_pencilRowCoeff z
  have hd : Measurable (pencilRowOtherCoeff z) := measurable_pencilRowOtherCoeff z
  have hF : Measurable F :=
    hH.comp ((hc.comp measurable_fst).prodMk
      (((hc.comp measurable_fst).smul measurable_snd.fst).add
        ((hd.comp measurable_fst).smul measurable_snd.snd)))
  change (∫⁻ p : (J → ℂ) × (J → ℂ),
    F ((gaussianRowAction a p.1,gaussianRowAction a p.2),p) ∂μ.prod μ) = _
  have hReg := lintegral_two_gaussianRows_actions hσ a ha hF
  change (∫⁻ p : (J → ℂ) × (J → ℂ), F ((gaussianRowAction a p.1,gaussianRowAction a p.2),p) ∂μ.prod μ) =
    (∫⁻ u : ℂ × ℂ, ∫⁻ q : (J → ℂ) × (J → ℂ),
      F (u,(gaussianRowAtAction a u.1 q.1,gaussianRowAtAction a u.2 q.2)) ∂μ.prod μ ∂ν.prod ν) at hReg
  rw [hReg]
  have hNull : ∀ᵐ v ∂ν, v ≠ 0 := by
    unfold ν
    rw [circularGaussian_eq_withDensity (gaussianRowActionVariance_pos hσ ha).ne']
    have hv : ∀ᵐ v : ℂ ∂volume, v ≠ 0 := by rw [ae_iff]; simp
    exact (withDensity_absolutelyContinuous _ _).ae_le hv
  have hU : ∀ᵐ u : ℂ × ℂ ∂ν.prod ν, u.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hNull
  apply lintegral_congr_ae
  filter_upwards [hU] with u hu
  let c := pencilRowCoeff z u
  let d := pencilRowOtherCoeff z u
  let G (x : J → ℂ) := H (c,x)
  let L (q : (J → ℂ) × (J → ℂ)) :=
    c • gaussianRowAtAction a u.1 q.1 + d • gaussianRowAtAction a u.2 q.2
  have hG : Measurable G := hH.comp (measurable_const.prodMk measurable_id)
  have hL : Measurable L := by
    have h₁ : Measurable (gaussianRowAtAction a u.1) :=
      (continuous_gaussianRowAtAction a).measurable.comp (measurable_const.prodMk measurable_id)
    have h₂ : Measurable (gaussianRowAtAction a u.2) :=
      (continuous_gaussianRowAtAction a).measurable.comp (measurable_const.prodMk measurable_id)
    exact ((h₁.comp measurable_fst).const_smul c).add ((h₂.comp measurable_snd).const_smul d)
  have hA : Measurable (gaussianRowAtAction a (c*z)) :=
    (continuous_gaussianRowAtAction a).measurable.comp (measurable_const.prodMk measurable_id)
  have hMix : (μ.prod μ).map L = μ.map (gaussianRowAtAction a (c*z)) :=
    map_gaussianPinnedPencilRow σ a z u.1 u.2 (Or.inr hu)
  change (∫⁻ q, G (L q) ∂μ.prod μ) = ∫⁻ x, G (gaussianRowAtAction a (c*z) x) ∂μ
  rw [← lintegral_map hG hL, hMix, lintegral_map hG hA]

end NHBandPoisson
