module

public import NHBandPoisson.GaussianPinnedRowSplit
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Two joint-law descriptions of a Gaussian row and its action. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Reconstruct a Gaussian row from an independent residual and the prescribed
value of its linear action. -/
noncomputable def gaussianRowAtAction (a : J → ℂ) (u : ℂ) (x : J → ℂ) : J → ℂ :=
  gaussianRowResidual a x + gaussianRowLift a u

omit [DecidableEq J] in
theorem continuous_gaussianRowAtAction (a : J → ℂ) :
    Continuous (fun p : ℂ × (J → ℂ) ↦ gaussianRowAtAction a p.1 p.2) :=
  ((continuous_gaussianRowResidual a).comp continuous_snd).add
    ((continuous_gaussianRowLift a).comp continuous_fst)

theorem measurable_pinnedRowActionIntegrand (σ : ℝ≥0) (a : J → ℂ) (i : J)
    {F : ℂ × (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : ℂ × (RowOffPin i → ℂ) ↦ circularGaussianDensity σ
      (p.1 - gaussianOffPinAction a i p.2) * F (p.1, solvedGaussianRow a i p.1 p.2)) :=
  ((measurable_circularGaussianDensity σ).comp (measurable_fst.sub
    ((continuous_gaussianOffPinAction a i).measurable.comp measurable_snd))).mul
    (hF.comp (measurable_fst.prodMk (continuous_solvedGaussianRow a i).measurable))

/-- Solve the singled-out coordinate by a translation, keeping all other
coordinates at their original Gaussian law. -/
theorem lintegral_gaussianRowAction_solvedPin {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (i : J) (ha : a i = 1) {F : ℂ × (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (gaussianRowAction a x,x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
      ∫⁻ u, ∫⁻ y, circularGaussianDensity σ (u - gaussianOffPinAction a i y) *
        F (u, solvedGaussianRow a i u y) ∂Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ) := by
  let ν := Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)
  let H (x : J → ℂ) := F (gaussianRowAction a x,x)
  have hH : Measurable H := hF.comp ((continuous_gaussianRowAction a).measurable.prodMk measurable_id)
  have hK : Measurable (fun p ↦ H (insertPinnedRow i p)) :=
    hH.comp (continuous_insertPinnedRow i).measurable
  change (∫⁻ x, H x ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) = _
  rw [← map_prod_insertPinnedRow σ i, lintegral_map hH (continuous_insertPinnedRow i).measurable,
    lintegral_prod _ hK.aemeasurable]
  let G (p : ℂ × (RowOffPin i → ℂ)) := circularGaussianDensity σ (p.1 - gaussianOffPinAction a i p.2) *
    F (p.1, solvedGaussianRow a i p.1 p.2)
  have hG : Measurable G := measurable_pinnedRowActionIntegrand σ a i hF
  have hInner (y : RowOffPin i → ℂ) :
      (∫⁻ s, H (insertPinnedRow i (y,s)) ∂circularGaussian σ) = ∫⁻ u, G (u,y) := by
    let b := gaussianOffPinAction a i y
    have hL : Measurable (fun s : ℂ ↦ H (insertPinnedRow i (y,s))) :=
      hK.comp (measurable_const.prodMk measurable_id)
    rw [circularGaussian_eq_withDensity hσ.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hL]
    have hm : Measurable (fun u : ℂ ↦ G (u,y)) := hG.comp (measurable_id.prodMk measurable_const)
    refine (lintegral_congr (fun s : ℂ ↦ ?_)).trans
      ((measurePreserving_add_right volume b).lintegral_comp hm)
    change circularGaussianDensity σ s * H (insertPinnedRow i (y,s)) = G (s + b,y)
    unfold H G
    rw [gaussianRowAction_insertPinnedRow a i ha, add_comm b s]
    simp only [solvedGaussianRow, show gaussianOffPinAction a i y = b from rfl, add_sub_cancel_right]
  simp_rw [hInner]
  change (∫⁻ y, ∫⁻ u, G (u,y) ∂volume ∂ν) = _
  exact lintegral_lintegral_swap (f := fun y u ↦ G (u,y))
    (hG.comp measurable_swap).aemeasurable

omit [DecidableEq J] in
/-- The same joint law from Gaussian regression and independence of the
residual. -/
theorem lintegral_gaussianRowAction_regression {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (ha : ∃ j, a j ≠ 0) {F : ℂ × (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (gaussianRowAction a x,x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
      ∫⁻ u, circularGaussianDensity (gaussianRowActionVariance σ a) u *
        ∫⁻ x, F (u, gaussianRowAtAction a u x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let S := gaussianRowAction a
  let R := gaussianRowResidual a
  let G (p : ℂ × (J → ℂ)) := F (p.1, p.2 + gaussianRowLift a p.1)
  have hS : Measurable S := (continuous_gaussianRowAction a).measurable
  have hR : Measurable R := (continuous_gaussianRowResidual a).measurable
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    (measurable_snd.add ((continuous_gaussianRowLift a).measurable.comp measurable_fst)))
  have hpos : 0 < ∑ j, ‖a j‖ ^ 2 := by
    obtain ⟨i,hi⟩ := ha
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j ↦ ‖a j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hInd := indepFun_gaussianRowAction_residual σ a hpos
  have hMap : μ.map (fun x ↦ (S x,R x)) = (circularGaussian (gaussianRowActionVariance σ a)).prod (μ.map R) := by
    rw [hInd.map_prod_eq_prod_map_map hS.aemeasurable hR.aemeasurable, map_gaussianRowAction_circularGaussian]
  have he (x : J → ℂ) : F (S x,x) = G (S x,R x) := by
    simp only [G, S, R, gaussianRowResidual_add_lift]
  change (∫⁻ x, F (S x,x) ∂μ) = _
  simp_rw [he]
  rw [← lintegral_map hG (hS.prodMk hR), hMap, lintegral_prod _ hG.aemeasurable]
  have hh (u : ℂ) : (∫⁻ r, G (u,r) ∂μ.map R) = ∫⁻ x, F (u,gaussianRowAtAction a u x) ∂μ := by
    have hGu : Measurable (fun r : J → ℂ ↦ G (u,r)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hGu hR
  simp_rw [hh]
  have hM : Measurable (fun u ↦ ∫⁻ x, F (u,gaussianRowAtAction a u x) ∂μ) :=
    (hF.comp (measurable_fst.prodMk (continuous_gaussianRowAtAction a).measurable)).lintegral_prod_right'
  rw [circularGaussian_eq_withDensity (gaussianRowActionVariance_pos hσ ha).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity _) hM]
  rfl

end NHBandPoisson
