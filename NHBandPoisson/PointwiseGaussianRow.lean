module

public import NHBandPoisson.GaussianRowJointAction
public import NHBandPoisson.PointwiseRegression
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Pointwise identification of the Gaussian slice obtained by solving a pin. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BoundedContinuousFunction

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def pinnedGaussianRowDensity (σ : ℝ≥0) (a : J → ℂ) (i : J)
    (H : (J → ℂ) → ℝ≥0∞) (u : ℂ) : ℝ≥0∞ :=
  ∫⁻ y, circularGaussianDensity σ (u - gaussianOffPinAction a i y) *
    H (solvedGaussianRow a i u y) ∂Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)

noncomputable def regressedGaussianRowDensity (σ : ℝ≥0) (a : J → ℂ)
    (H : (J → ℂ) → ℝ≥0∞) (u : ℂ) : ℝ≥0∞ :=
  circularGaussianDensity (gaussianRowActionVariance σ a) u *
    ∫⁻ x, H (gaussianRowAtAction a u x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)

theorem pinnedGaussianRowDensity_ae_eq {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (i : J) (ha : a i = 1) {H : (J → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    pinnedGaussianRowDensity σ a i H =ᵐ[(volume : Measure ℂ)]
      regressedGaussianRowDensity σ a H := by
  let L := pinnedGaussianRowDensity σ a i H
  let R := regressedGaussianRowDensity σ a H
  let μ : Measure ℂ := volume
  have hM : Measurable (fun p : ℂ × (J → ℂ) ↦ H p.2) := hH.comp measurable_snd
  have hL : Measurable L := (measurable_pinnedRowActionIntegrand σ a i hM).lintegral_prod_right'
  have hR : Measurable R := (measurable_circularGaussianDensity _).mul
    (hH.comp (continuous_gaussianRowAtAction a).measurable).lintegral_prod_right'
  apply (withDensity_eq_iff_of_sigmaFinite (μ := μ) hL.aemeasurable hR.aemeasurable).1
  ext S hS
  rw [withDensity_apply L hS, withDensity_apply R hS, ← lintegral_indicator hS, ← lintegral_indicator hS]
  let T := {p : ℂ × (J → ℂ) | p.1 ∈ S}
  let F := T.indicator (fun p ↦ H p.2)
  have hF : Measurable F := hM.indicator (measurable_fst hS)
  have hd := lintegral_gaussianRowAction_solvedPin hσ a i ha hF
  have hr := lintegral_gaussianRowAction_regression hσ a ⟨i, by simp [ha]⟩ hF
  have hl (u : ℂ) :
      (∫⁻ y, circularGaussianDensity σ (u - gaussianOffPinAction a i y) *
        F (u, solvedGaussianRow a i u y) ∂Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)) =
        S.indicator L u := by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      apply lintegral_congr
      intro y
      rw [show F (u, solvedGaussianRow a i u y) = H (solvedGaussianRow a i u y)
        from Set.indicator_of_mem (show (u, solvedGaussianRow a i u y) ∈ T from hu) _]
    · rw [Set.indicator_of_notMem hu]
      have hz (y : RowOffPin i → ℂ) : F (u, solvedGaussianRow a i u y) = 0 :=
        Set.indicator_of_notMem (show (u, solvedGaussianRow a i u y) ∉ T from hu) _
      simp only [hz, mul_zero, lintegral_zero]
  have hk (u : ℂ) :
      circularGaussianDensity (gaussianRowActionVariance σ a) u *
        (∫⁻ x, F (u, gaussianRowAtAction a u x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
        S.indicator R u := by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      unfold R regressedGaussianRowDensity
      congr 1
      apply lintegral_congr
      intro x
      exact Set.indicator_of_mem (show (u, gaussianRowAtAction a u x) ∈ T from hu) _
    · rw [Set.indicator_of_notMem hu]
      have hz (x : J → ℂ) : F (u, gaussianRowAtAction a u x) = 0 :=
        Set.indicator_of_notMem (show (u, gaussianRowAtAction a u x) ∉ T from hu) _
      simp only [hz, mul_zero, lintegral_zero]
  exact (lintegral_congr hl).symm.trans ((hd.symm.trans hr).trans (lintegral_congr hk))

private theorem continuous_weightedGaussianLIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ≥0} (hσ : 0 < σ)
    {b : ℂ × X → ℂ} (hb : Measurable b) (hb' : ∀ x, Continuous (fun u ↦ b (u,x)))
    {f : ℂ × X → ℝ} (hf : Measurable f) (hf' : ∀ x, Continuous (fun u ↦ f (u,x)))
    (h₀ : ∀ p, 0 ≤ f p) (C : ℝ) (hC : ∀ p, f p ≤ C) :
    Continuous (fun u ↦ ∫⁻ x, circularGaussianDensity σ (b (u,x)) * ENNReal.ofReal (f (u,x)) ∂μ) := by
  simp_rw [circularGaussianDensity_eq_ofReal hσ, ← ENNReal.ofReal_mul (circularGaussianDensityReal_nonneg _ _)]
  apply continuous_lintegral_bounded_ofReal μ (C := circularGaussianDensityReal σ 0 * C)
  · intro u
    have hm : Measurable (fun x : X ↦ (u,x)) := measurable_const.prodMk measurable_id
    exact (((continuous_circularGaussianDensityReal σ).measurable.comp hb).mul hf).comp hm
  · intro x
    exact ((continuous_circularGaussianDensityReal σ).comp (hb' x)).mul (hf' x)
  · exact fun u x ↦ mul_nonneg (circularGaussianDensityReal_nonneg _ _) (h₀ (u,x))
  · exact fun u x ↦ mul_le_mul (circularGaussianDensityReal_le_at_zero _ _) (hC (u,x))
      (h₀ (u,x)) (circularGaussianDensityReal_nonneg _ _)

theorem pinnedGaussianRowDensity_eq_of_boundedContinuous {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (i : J) (ha : a i = 1) {H : (J → ℂ) → ℝ} (hH : Continuous H)
    (h₀ : ∀ x, 0 ≤ H x) (C : ℝ) (hC : ∀ x, H x ≤ C) :
    pinnedGaussianRowDensity σ a i (fun x ↦ ENNReal.ofReal (H x)) =
      regressedGaussianRowDensity σ a (fun x ↦ ENNReal.ofReal (H x)) := by
  have hSL := continuous_solvedGaussianRow a i
  have hSR := continuous_gaussianRowAtAction a
  have hCvar : 0 < gaussianRowActionVariance σ a := gaussianRowActionVariance_pos hσ ⟨i, by simp [ha]⟩
  apply Measure.eq_of_ae_eq
    (pinnedGaussianRowDensity_ae_eq hσ a i ha (ENNReal.measurable_ofReal.comp hH.measurable))
  · unfold pinnedGaussianRowDensity
    exact continuous_weightedGaussianLIntegral hσ
      (b := fun p : ℂ × (RowOffPin i → ℂ) ↦ p.1 - gaussianOffPinAction a i p.2)
      (measurable_fst.sub ((continuous_gaussianOffPinAction a i).measurable.comp measurable_snd))
      (fun y ↦ by
        change Continuous (fun u : ℂ ↦ u - gaussianOffPinAction a i y)
        exact continuous_id.sub continuous_const) (hH.comp hSL).measurable
      (fun y ↦ hH.comp (hSL.comp (continuous_id.prodMk continuous_const)))
      (fun _ ↦ h₀ _) C (fun _ ↦ hC _)
  · unfold regressedGaussianRowDensity
    have hInt (u : ℂ) : Measurable (fun x ↦ ENNReal.ofReal (H (gaussianRowAtAction a u x))) :=
      ENNReal.measurable_ofReal.comp (hH.comp (hSR.comp (continuous_const.prodMk continuous_id))).measurable
    have hEq (u : ℂ) : circularGaussianDensity (gaussianRowActionVariance σ a) u *
        (∫⁻ x, ENNReal.ofReal (H (gaussianRowAtAction a u x)) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
        ∫⁻ x, circularGaussianDensity (gaussianRowActionVariance σ a) u *
          ENNReal.ofReal (H (gaussianRowAtAction a u x)) ∂Measure.pi (fun _ : J ↦ circularGaussian σ) :=
      (lintegral_const_mul _ (hInt u)).symm
    change Continuous (fun u ↦ circularGaussianDensity (gaussianRowActionVariance σ a) u *
      ∫⁻ x, ENNReal.ofReal (H (gaussianRowAtAction a u x)) ∂Measure.pi (fun _ : J ↦ circularGaussian σ))
    rw [funext hEq]
    exact continuous_weightedGaussianLIntegral hCvar measurable_fst
      (fun _ ↦ continuous_id) (hH.comp hSR).measurable
      (fun x ↦ hH.comp (hSR.comp (continuous_id.prodMk continuous_const)))
      (fun _ ↦ h₀ _) C (fun _ ↦ hC _)

noncomputable def pinnedGaussianRowMeasure (σ : ℝ≥0) (a : J → ℂ) (i : J) (u : ℂ) :
    Measure (J → ℂ) :=
  ((Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)).withDensity
    (fun y ↦ circularGaussianDensity σ (u - gaussianOffPinAction a i y))).map (solvedGaussianRow a i u)

noncomputable def regressedGaussianRowMeasure (σ : ℝ≥0) (a : J → ℂ) (u : ℂ) :
    Measure (J → ℂ) :=
  circularGaussianDensity (gaussianRowActionVariance σ a) u •
    (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (gaussianRowAtAction a u)

theorem lintegral_pinnedGaussianRowMeasure (σ : ℝ≥0) (a : J → ℂ) (i : J) (u : ℂ)
    {H : (J → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x ∂pinnedGaussianRowMeasure σ a i u) = pinnedGaussianRowDensity σ a i H u := by
  have hs : Measurable (solvedGaussianRow a i u) :=
    ((continuous_solvedGaussianRow a i).comp (continuous_const.prodMk continuous_id)).measurable
  let D (y : RowOffPin i → ℂ) := circularGaussianDensity σ (u - gaussianOffPinAction a i y)
  have hD : Measurable D := (measurable_circularGaussianDensity σ).comp
    (measurable_const.sub (continuous_gaussianOffPinAction a i).measurable)
  have hK : Measurable (fun y ↦ H (solvedGaussianRow a i u y)) := hH.comp hs
  rw [pinnedGaussianRowMeasure, lintegral_map hH hs]
  change (∫⁻ y, H (solvedGaussianRow a i u y) ∂(Measure.pi (fun _ ↦ circularGaussian σ)).withDensity D) = _
  exact lintegral_withDensity_eq_lintegral_mul _ hD hK

omit [DecidableEq J] in
theorem lintegral_regressedGaussianRowMeasure (σ : ℝ≥0) (a : J → ℂ) (u : ℂ)
    {H : (J → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x ∂regressedGaussianRowMeasure σ a u) = regressedGaussianRowDensity σ a H u := by
  have hs : Measurable (gaussianRowAtAction a u) :=
    ((continuous_gaussianRowAtAction a).comp (continuous_const.prodMk continuous_id)).measurable
  rw [regressedGaussianRowMeasure, lintegral_smul_measure, lintegral_map hH hs]
  rfl

/-- The two Gaussian slice measures agree at every prescribed action. -/
theorem pinnedGaussianRowMeasure_eq {σ : ℝ≥0} (hσ : 0 < σ)
    (a : J → ℂ) (i : J) (ha : a i = 1) (u : ℂ) :
    pinnedGaussianRowMeasure σ a i u = regressedGaussianRowMeasure σ a u := by
  let ν := Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)
  let D (y : RowOffPin i → ℂ) := circularGaussianDensity σ (u - gaussianOffPinAction a i y)
  have hfin : IsFiniteMeasure (ν.withDensity D) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    have hb (y) : D y ≤ ENNReal.ofReal (circularGaussianDensityReal σ 0) := by
      dsimp only [D]
      rw [circularGaussianDensity_eq_ofReal hσ]
      exact ENNReal.ofReal_le_ofReal (circularGaussianDensityReal_le_at_zero _ _)
    exact (lintegral_mono hb).trans_lt (by simp)
  let : IsFiniteMeasure (pinnedGaussianRowMeasure σ a i u) :=
    isFiniteMeasure_map (ν.withDensity D) (solvedGaussianRow a i u)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let H (x : J → ℂ) := (f x : ℝ)
  have hH : Continuous H := NNReal.continuous_coe.comp f.continuous
  have hf : (fun x ↦ ENNReal.ofReal (H x)) = fun x ↦ (f x : ℝ≥0∞) := by ext x; simp [H]
  let C : ℝ := nndist f 0
  have hB (x) : H x ≤ C := by
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x
  have hm : Measurable (fun x ↦ ENNReal.ofReal (H x)) :=
    ENNReal.measurable_ofReal.comp hH.measurable
  simp_rw [← hf]
  rw [lintegral_pinnedGaussianRowMeasure _ _ _ _ hm,
      lintegral_regressedGaussianRowMeasure _ _ _ hm,
      pinnedGaussianRowDensity_eq_of_boundedContinuous hσ a i ha hH (fun _ ↦ NNReal.coe_nonneg _) C hB]

/-- Pin completion and Gaussian regression give identical weighted integrals
for every measurable nonnegative mark. -/
theorem pinnedGaussianRowDensity_eq {σ : ℝ≥0} (hσ : 0 < σ) (a : J → ℂ)
    (i : J) (ha : a i = 1) {H : (J → ℂ) → ℝ≥0∞} (hH : Measurable H) (u : ℂ) :
    pinnedGaussianRowDensity σ a i H u = regressedGaussianRowDensity σ a H u := by
  rw [← lintegral_pinnedGaussianRowMeasure _ _ _ _ hH,
    ← lintegral_regressedGaussianRowMeasure _ _ _ hH, pinnedGaussianRowMeasure_eq hσ a i ha u]

end NHBandPoisson
