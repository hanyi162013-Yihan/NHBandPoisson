module

public import NHBandPoisson.BandRegression
public import NHBandPoisson.ConstraintChangeOfVariables
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Equality of the two descriptions of an eigenpair constraint density. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def actionDensityFromDiagonal (v : BandVector W ℓ)
    (H : BandMatrix W ℓ → ℝ≥0∞) (s : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹) *
    (diagonalDensity W ℓ (completeDiagonal (assembleOffDiagonal b) v s) *
      H (matrixWithAction (assembleOffDiagonal b) v s)) ∂offDiagonalLaw W ℓ

noncomputable def actionDensityFromRegression (v : BandVector W ℓ)
    (H : BandMatrix W ℓ → ℝ≥0∞) (s : BandVector W ℓ) : ℝ≥0∞ :=
  rowActionDensity v s * ∫⁻ x, H (conditionedMatrix v s x) ∂rowsLaw W ℓ

private theorem measurable_actionDensityFromDiagonal (v : BandVector W ℓ)
    {H : BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (actionDensityFromDiagonal v H) := by
  let p (x : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ)) :=
    (assembleOffDiagonal x.2, x.1)
  have hp : Continuous p :=
    ((continuous_assembleOffDiagonal W ℓ).comp continuous_snd).prodMk continuous_fst
  have hd : Measurable (fun x ↦ completeDiagonal (p x).1 v (p x).2) :=
    ((continuous_completeDiagonal_joint v).comp hp).measurable
  have hM : Measurable (fun x ↦ matrixWithAction (p x).1 v (p x).2) :=
    ((continuous_matrixWithAction_joint v).comp hp).measurable
  unfold actionDensityFromDiagonal
  exact (measurable_const.mul
    (((measurable_diagonalDensity W ℓ).comp hd).mul (hH.comp hM))).lintegral_prod_right'

private theorem measurable_rowActionDensity (v : BandVector W ℓ) :
    Measurable (rowActionDensity v) :=
  Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_circularGaussianDensity (rowComponentVariance i v)).comp (measurable_pi_apply i)

private theorem measurable_actionDensityFromRegression (v : BandVector W ℓ)
    {H : BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (actionDensityFromRegression v H) :=
  (measurable_rowActionDensity v).mul
    ((hH.comp (measurable_conditionedMatrix v)).lintegral_prod_right')

/-- Completing the diagonal gives the same weighted density as Gaussian
regression, almost everywhere in the prescribed action. -/
theorem actionDensity_ae_eq (hW : 0 < W) (v : BandVector W ℓ) (hv : ∀ j, v j ≠ 0)
    {H : BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    actionDensityFromDiagonal v H =ᵐ[(volume : Measure (BandVector W ℓ))]
      actionDensityFromRegression v H := by
  let μ : Measure (BandVector W ℓ) := volume
  let L := actionDensityFromDiagonal v H
  let R := actionDensityFromRegression v H
  have hL : Measurable L := measurable_actionDensityFromDiagonal v hH
  have hR : Measurable R := measurable_actionDensityFromRegression v hH
  apply (withDensity_eq_iff_of_sigmaFinite (μ := μ) hL.aemeasurable hR.aemeasurable).1
  ext S hS
  rw [withDensity_apply L hS, withDensity_apply R hS,
    ← lintegral_indicator hS, ← lintegral_indicator hS]
  let T := {p : BandVector W ℓ × BandMatrix W ℓ | p.1 ∈ S}
  let F := T.indicator (fun p ↦ H p.2)
  have hT : MeasurableSet T := measurable_fst hS
  have hF : Measurable F := (hH.comp measurable_snd).indicator hT
  have hd := lintegral_matrixLaw_diagonalAction hW v hv hF
  have hr := lintegral_matrixLaw_regression v hv hF
  have hvar (i : Site W ℓ) : rowComponentVariance i v ≠ 0 :=
    (rowComponentVariance_pos_of_coord_ne_zero hW i v (hv i)).ne'
  rw [matrixLaw_mulVec_eq_withDensity v hvar] at hr
  have hInt : Measurable (fun s ↦ ∫⁻ x, F (s, conditionedMatrix v s x) ∂rowsLaw W ℓ) :=
    (hF.comp (measurable_fst.prodMk (measurable_conditionedMatrix v))).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul μ (measurable_rowActionDensity v) hInt] at hr
  have hl (s : BandVector W ℓ) :
      (∫⁻ b, ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹) *
        (diagonalDensity W ℓ (completeDiagonal (assembleOffDiagonal b) v s) *
          F (s, matrixWithAction (assembleOffDiagonal b) v s)) ∂offDiagonalLaw W ℓ) =
      S.indicator L s := by
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs]
      apply lintegral_congr
      intro b
      unfold F
      rw [Set.indicator_of_mem (show (s, matrixWithAction (assembleOffDiagonal b) v s) ∈ T from hs)]
    · rw [Set.indicator_of_notMem hs]
      have hz (b : OffDiagonalEntry W ℓ → ℂ) :
          F (s, matrixWithAction (assembleOffDiagonal b) v s) = 0 :=
        Set.indicator_of_notMem (show (s, matrixWithAction (assembleOffDiagonal b) v s) ∉ T from hs) _
      simp only [hz, mul_zero, lintegral_zero]
  have hk (s : BandVector W ℓ) :
      rowActionDensity v s * (∫⁻ x, F (s, conditionedMatrix v s x) ∂rowsLaw W ℓ) =
        S.indicator R s := by
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs]
      unfold R actionDensityFromRegression
      congr 1
      apply lintegral_congr
      intro x
      exact Set.indicator_of_mem (show (s, conditionedMatrix v s x) ∈ T from hs) _
    · rw [Set.indicator_of_notMem hs]
      have hz (x : BandRows W ℓ) : F (s, conditionedMatrix v s x) = 0 :=
        Set.indicator_of_notMem (show (s, conditionedMatrix v s x) ∉ T from hs) _
      simp only [hz, mul_zero, lintegral_zero]
  exact (lintegral_congr hl).symm.trans ((hd.symm.trans hr).trans (lintegral_congr hk))

theorem continuous_lintegral_bounded_ofReal {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : X → Y → ℝ}
    (hm : ∀ s, Measurable (f s)) (hc : ∀ y, Continuous (fun s ↦ f s y))
    (h₀ : ∀ s y, 0 ≤ f s y) (C : ℝ) (hC : ∀ s y, f s y ≤ C) :
    Continuous (fun s ↦ ∫⁻ y, ENNReal.ofReal (f s y) ∂μ) := by
  have hbound (s : X) : ∀ᵐ y ∂μ, ‖f s y‖ ≤ C :=
    ae_of_all _ (fun y ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ s y)] using hC s y)
  have hI := integrable_const (μ := μ) C
  have hc' : Continuous (fun s ↦ ∫ y, f s y ∂μ) :=
    continuous_of_dominated (fun s ↦ (hm s).aestronglyMeasurable) hbound hI (ae_of_all _ hc)
  have heq : (fun s ↦ ∫⁻ y, ENNReal.ofReal (f s y) ∂μ) =
      fun s ↦ ENNReal.ofReal (∫ y, f s y ∂μ) := by
    funext s
    exact (ofReal_integral_eq_lintegral_ofReal
      (hI.mono' (hm s).aestronglyMeasurable (hbound s)) (ae_of_all _ (h₀ s))).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp hc'

private noncomputable def gaussianProdDensityReal (σ : Site W ℓ → ℝ≥0) (s : BandVector W ℓ) : ℝ :=
  ∏ j, circularGaussianDensityReal (σ j) (s j)

private theorem continuous_gaussianProdDensityReal (σ : Site W ℓ → ℝ≥0) :
    Continuous (gaussianProdDensityReal σ) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_circularGaussianDensityReal (σ j)).comp (continuous_apply j)

private theorem gaussianProdDensityReal_nonneg (σ : Site W ℓ → ℝ≥0) (s : BandVector W ℓ) :
    0 ≤ gaussianProdDensityReal σ s :=
  Finset.prod_nonneg fun j _ ↦ circularGaussianDensityReal_nonneg (σ j) (s j)

private theorem gaussianProdDensityReal_le_at_zero (σ : Site W ℓ → ℝ≥0) (s : BandVector W ℓ) :
    gaussianProdDensityReal σ s ≤ gaussianProdDensityReal σ 0 :=
  Finset.prod_le_prod₀ (fun j _ ↦ circularGaussianDensityReal_nonneg (σ j) (s j))
    (fun j _ ↦ circularGaussianDensityReal_le_at_zero (σ j) (s j))

private theorem gaussianProdDensityReal_ofReal (σ : Site W ℓ → ℝ≥0) (hσ : ∀ j, 0 < σ j)
    (s : BandVector W ℓ) :
    ENNReal.ofReal (gaussianProdDensityReal σ s) = ∏ j, circularGaussianDensity (σ j) (s j) := by
  unfold gaussianProdDensityReal
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ circularGaussianDensityReal_nonneg _ _)]
  simp_rw [circularGaussianDensity_eq_ofReal (hσ _)]

set_option maxHeartbeats 700000 in
private theorem continuous_actionDensityFromDiagonal_ofReal (hW : 0 < W) (v : BandVector W ℓ)
    {G : BandMatrix W ℓ → ℝ} (hG : Continuous G) (h₀ : ∀ A, 0 ≤ G A)
    (C : ℝ) (hC : ∀ A, G A ≤ C) :
    Continuous (actionDensityFromDiagonal v (fun A ↦ ENNReal.ofReal (G A))) := by
  let σ : Site W ℓ → ℝ≥0 := fun _ ↦ (6 * (W : ℝ≥0))⁻¹
  let J : ℝ := (∏ j, ‖v j‖ ^ 2)⁻¹
  let D := gaussianProdDensityReal σ
  let f (s : BandVector W ℓ) (b : OffDiagonalEntry W ℓ → ℂ) :=
    J * (D (completeDiagonal (assembleOffDiagonal b) v s) *
      G (matrixWithAction (assembleOffDiagonal b) v s))
  have hJ : 0 ≤ J := inv_nonneg.mpr (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _))
  have hσ (j : Site W ℓ) : 0 < σ j := by dsimp [σ]; positivity
  have hD (d : BandVector W ℓ) : diagonalDensity W ℓ d = ENNReal.ofReal (D d) :=
    (gaussianProdDensityReal_ofReal σ hσ d).symm
  have hDp := gaussianProdDensityReal_nonneg σ
  have hDb := gaussianProdDensityReal_le_at_zero σ
  have hAc : Continuous (fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦ f p.1 p.2) := by
    let e (p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ)) := (assembleOffDiagonal p.2, p.1)
    have he : Continuous e :=
      ((continuous_assembleOffDiagonal W ℓ).comp continuous_snd).prodMk continuous_fst
    exact continuous_const.mul
      (((continuous_gaussianProdDensityReal σ).comp ((continuous_completeDiagonal_joint v).comp he)).mul
        (hG.comp ((continuous_matrixWithAction_joint v).comp he)))
  have heq : actionDensityFromDiagonal v (fun A ↦ ENNReal.ofReal (G A)) =
      fun s ↦ ∫⁻ b, ENNReal.ofReal (f s b) ∂offDiagonalLaw W ℓ := by
    funext s
    unfold actionDensityFromDiagonal
    apply lintegral_congr
    intro b
    unfold f
    rw [hD, ENNReal.ofReal_mul hJ, ENNReal.ofReal_mul (hDp _)]
  have hm (s : BandVector W ℓ) : Measurable (f s) := by
    change Measurable ((fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦ f p.1 p.2) ∘
      fun b ↦ (s, b))
    exact (hAc.comp (continuous_const.prodMk continuous_id)).measurable
  have hc (b : OffDiagonalEntry W ℓ → ℂ) : Continuous (fun s ↦ f s b) := by
    change Continuous ((fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦ f p.1 p.2) ∘
      fun s ↦ (s, b))
    exact hAc.comp (continuous_id.prodMk continuous_const)
  have hf₀ (s : BandVector W ℓ) (b : OffDiagonalEntry W ℓ → ℂ) : 0 ≤ f s b := by
    dsimp only [f]
    exact mul_nonneg hJ (mul_nonneg (hDp (completeDiagonal (assembleOffDiagonal b) v s))
      (h₀ (matrixWithAction (assembleOffDiagonal b) v s)))
  have hfC (s : BandVector W ℓ) (b : OffDiagonalEntry W ℓ → ℂ) : f s b ≤ J * (D 0 * C) := by
    dsimp only [f]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hDb (completeDiagonal (assembleOffDiagonal b) v s))
        (hC (matrixWithAction (assembleOffDiagonal b) v s)) (h₀ _) (hDp 0)) hJ
  rw [heq]
  exact continuous_lintegral_bounded_ofReal (offDiagonalLaw W ℓ) (f := f) hm hc hf₀ _ hfC

set_option maxHeartbeats 700000 in
private theorem continuous_actionDensityFromRegression_ofReal (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) {G : BandMatrix W ℓ → ℝ} (hG : Continuous G) (h₀ : ∀ A, 0 ≤ G A)
    (C : ℝ) (hC : ∀ A, G A ≤ C) :
    Continuous (actionDensityFromRegression v (fun A ↦ ENNReal.ofReal (G A))) := by
  let σ (j : Site W ℓ) := rowComponentVariance j v
  let D := gaussianProdDensityReal σ
  let f (s : BandVector W ℓ) (b : BandRows W ℓ) := D s * G (conditionedMatrix v s b)
  have hσ (j : Site W ℓ) : 0 < σ j := rowComponentVariance_pos_of_coord_ne_zero hW _ _ (hv j)
  have hD (s : BandVector W ℓ) : rowActionDensity v s = ENNReal.ofReal (D s) :=
    (gaussianProdDensityReal_ofReal σ hσ s).symm
  have hDp := gaussianProdDensityReal_nonneg σ
  have hDb := gaussianProdDensityReal_le_at_zero σ
  have hAc : Continuous (fun p : BandVector W ℓ × BandRows W ℓ ↦ f p.1 p.2) :=
    ((continuous_gaussianProdDensityReal σ).comp continuous_fst).mul
      (hG.comp (continuous_conditionedMatrix v))
  have heq : actionDensityFromRegression v (fun A ↦ ENNReal.ofReal (G A)) =
      fun s ↦ ∫⁻ b, ENNReal.ofReal (f s b) ∂rowsLaw W ℓ := by
    funext s
    have hm : Measurable (fun b : BandRows W ℓ ↦ ENNReal.ofReal (G (conditionedMatrix v s b))) :=
      ENNReal.measurable_ofReal.comp
        (hG.measurable.comp ((measurable_conditionedMatrix v).comp
          (measurable_const.prodMk measurable_id)))
    unfold actionDensityFromRegression
    rw [hD, ← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro b
    unfold f
    rw [ENNReal.ofReal_mul (hDp _)]
  have hm (s : BandVector W ℓ) : Measurable (f s) := by
    change Measurable ((fun p : BandVector W ℓ × BandRows W ℓ ↦ f p.1 p.2) ∘ fun b ↦ (s, b))
    exact (hAc.comp (continuous_const.prodMk continuous_id)).measurable
  have hc (b : BandRows W ℓ) : Continuous (fun s ↦ f s b) := by
    change Continuous ((fun p : BandVector W ℓ × BandRows W ℓ ↦ f p.1 p.2) ∘ fun s ↦ (s, b))
    exact hAc.comp (continuous_id.prodMk continuous_const)
  have hf₀ (s : BandVector W ℓ) (b : BandRows W ℓ) : 0 ≤ f s b := by
    dsimp only [f]
    exact mul_nonneg (hDp s) (h₀ (conditionedMatrix v s b))
  have hfC (s : BandVector W ℓ) (b : BandRows W ℓ) : f s b ≤ D 0 * C := by
    dsimp only [f]
    exact mul_le_mul (hDb s) (hC (conditionedMatrix v s b)) (h₀ _) (hDp 0)
  rw [heq]
  exact continuous_lintegral_bounded_ofReal (rowsLaw W ℓ) (f := f) hm hc hf₀ _ hfC

/-- The diagonal and regression formulas agree at every prescribed action when
tested against a bounded nonnegative continuous observable. -/
theorem actionDensity_eq_of_boundedContinuous (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) {G : BandMatrix W ℓ → ℝ} (hG : Continuous G)
    (h₀ : ∀ A, 0 ≤ G A) (C : ℝ) (hC : ∀ A, G A ≤ C) :
    actionDensityFromDiagonal v (fun A ↦ ENNReal.ofReal (G A)) =
      actionDensityFromRegression v (fun A ↦ ENNReal.ofReal (G A)) :=
  Measure.eq_of_ae_eq
    (actionDensity_ae_eq hW v hv (ENNReal.measurable_ofReal.comp hG.measurable))
    (continuous_actionDensityFromDiagonal_ofReal hW v hG h₀ C hC)
    (continuous_actionDensityFromRegression_ofReal hW v hv hG h₀ C hC)

/-- Monotone truncation extends pointwise Gaussian regression to every
nonnegative continuous observable, including squared Jacobians. -/
theorem actionDensity_eq_of_nonnegContinuous (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) {G : BandMatrix W ℓ → ℝ} (hG : Continuous G) (h₀ : ∀ A, 0 ≤ G A) :
    actionDensityFromDiagonal v (fun A ↦ ENNReal.ofReal (G A)) =
      actionDensityFromRegression v (fun A ↦ ENNReal.ofReal (G A)) := by
  let T (n : ℕ) (A : BandMatrix W ℓ) := ENNReal.ofReal (min (G A) (n : ℝ))
  have hT (n : ℕ) : Measurable (T n) :=
    ENNReal.measurable_ofReal.comp (hG.min continuous_const).measurable
  have hm : Monotone T := fun n m hnm A ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left (G A) (by exact_mod_cast hnm))
  have hsup (A : BandMatrix W ℓ) : ENNReal.ofReal (G A) = ⨆ n, T n A := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (G A)
    exact (show ENNReal.ofReal (G A) = T n A by simp only [T, min_eq_left hn]) ▸
      le_iSup (fun m ↦ T m A) n
  have hEq (n : ℕ) : actionDensityFromDiagonal v (T n) = actionDensityFromRegression v (T n) :=
    actionDensity_eq_of_boundedContinuous hW v hv (hG.min continuous_const)
      (fun A ↦ le_min (h₀ A) (Nat.cast_nonneg n)) (n : ℝ) (fun A ↦ min_le_right _ _)
  funext s
  have hL : actionDensityFromDiagonal v (fun A ↦ ENNReal.ofReal (G A)) s =
      ⨆ n, actionDensityFromDiagonal v (T n) s := by
    let O (b : OffDiagonalEntry W ℓ → ℂ) := assembleOffDiagonal b
    let ξ (b : OffDiagonalEntry W ℓ → ℂ) := (O b, s)
    have hξ : Continuous ξ := (continuous_assembleOffDiagonal W ℓ).prodMk continuous_const
    have hD : Measurable (fun b ↦ diagonalDensity W ℓ (completeDiagonal (O b) v s)) :=
      (measurable_diagonalDensity W ℓ).comp (((continuous_completeDiagonal_joint v).comp hξ).measurable)
    have hM : Measurable (fun b ↦ matrixWithAction (O b) v s) :=
      ((continuous_matrixWithAction_joint v).comp hξ).measurable
    unfold actionDensityFromDiagonal
    simp_rw [hsup, ENNReal.mul_iSup]
    exact lintegral_iSup (fun n ↦ measurable_const.mul (hD.mul ((hT n).comp hM)))
      (fun _ _ hnm _ ↦ by gcongr; exact hm hnm _)
  have hR : actionDensityFromRegression v (fun A ↦ ENNReal.ofReal (G A)) s =
      ⨆ n, actionDensityFromRegression v (T n) s := by
    have hM : Measurable (fun b ↦ conditionedMatrix v s b) :=
      (measurable_conditionedMatrix v).comp (measurable_const.prodMk measurable_id)
    have he : (∫⁻ b, ENNReal.ofReal (G (conditionedMatrix v s b)) ∂rowsLaw W ℓ) =
        ⨆ n, ∫⁻ b, T n (conditionedMatrix v s b) ∂rowsLaw W ℓ := by
      simp_rw [hsup]
      exact lintegral_iSup (fun n ↦ (hT n).comp hM) (fun _ _ hnm b ↦ hm hnm (conditionedMatrix v s b))
    simp only [actionDensityFromRegression, he, ENNReal.mul_iSup]
  rw [hL, hR]
  exact iSup_congr (fun n ↦ congrFun (hEq n) s)

end NHBandPoisson
