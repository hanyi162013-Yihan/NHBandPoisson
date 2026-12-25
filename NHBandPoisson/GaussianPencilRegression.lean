module

public import NHBandPoisson.OpenKernelFullRegression
public import NHBandPoisson.GaussianRowJointAction

/-! The normalized pencil row has the same transverse Gaussian law as the
physical pinned row, with its prescribed action scaled by the pencil coefficient. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

private theorem circularGaussian_map_normalized_mix (σ : ℝ≥0) (c d : ℂ)
    (hcd : ‖c‖₊ ^ 2 + ‖d‖₊ ^ 2 = 1) :
    ((circularGaussian σ).prod (circularGaussian σ)).map
      (fun p : ℂ × ℂ ↦ c * p.1 + d * p.2) = circularGaussian σ := by
  let E := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ)
  let F (p : ℂ × ℂ) := c * p.1 + d * p.2
  have hF : Measurable F := by unfold F; fun_prop
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 2 ↦ circularGaussian σ))
      ((circularGaussian σ).prod (circularGaussian σ)) := measurePreserving_finTwoArrow _
  change ((circularGaussian σ).prod (circularGaussian σ)).map F = _
  rw [← hE.map_eq, Measure.map_map hF hE.measurable]
  have hMix : F ∘ E = gaussianRowAction (![c,d] : Fin 2 → ℂ) := by
    funext q
    simp [F, E, gaussianRowAction, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]
  rw [hMix, map_gaussianRowAction_circularGaussian]
  congr 1
  simp [gaussianRowActionVariance, Fin.sum_univ_two, ← mul_add, hcd]

variable {J : Type*} [Fintype J]

theorem map_gaussianRow_normalized_mix (σ : ℝ≥0) (c d : ℂ)
    (hcd : ‖c‖₊ ^ 2 + ‖d‖₊ ^ 2 = 1) :
    ((Measure.pi (fun _ : J ↦ circularGaussian σ)).prod
      (Measure.pi (fun _ : J ↦ circularGaussian σ))).map
        (fun p : (J → ℂ) × (J → ℂ) ↦ c • p.1 + d • p.2) =
      Measure.pi (fun _ : J ↦ circularGaussian σ) := by
  let μ := circularGaussian σ
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ J
  let F (p : (J → ℂ) × (J → ℂ)) := c • p.1 + d • p.2
  have hF : Measurable F := by unfold F; fun_prop
  have hE : MeasurePreserving E (Measure.pi (fun _ : J ↦ μ.prod μ))
      ((Measure.pi (fun _ : J ↦ μ)).prod (Measure.pi (fun _ : J ↦ μ))) :=
    measurePreserving_arrowProdEquivProdArrow ℂ ℂ J (fun _ ↦ μ) (fun _ ↦ μ)
  change ((Measure.pi (fun _ : J ↦ μ)).prod (Measure.pi (fun _ : J ↦ μ))).map F = _
  rw [← hE.map_eq, Measure.map_map hF hE.measurable]
  change (Measure.pi (fun _ : J ↦ μ.prod μ)).map
    (fun p : J → ℂ × ℂ ↦ fun j ↦ c * (p j).1 + d * (p j).2) = _
  have hG : Measurable (fun p : ℂ × ℂ ↦ c * p.1 + d * p.2) := by fun_prop
  rw [Measure.pi_map_pi (fun _ ↦ hG.aemeasurable)]
  simp only [μ, circularGaussian_map_normalized_mix σ c d hcd]

/-- Combining pinned rows with unit squared coefficients combines their
prescribed actions and preserves the transverse Gaussian distribution. -/
theorem map_gaussianRowAtAction_normalized_mix (σ : ℝ≥0) (a : J → ℂ)
    (u v c d : ℂ) (hcd : ‖c‖₊ ^ 2 + ‖d‖₊ ^ 2 = 1) :
    ((Measure.pi (fun _ : J ↦ circularGaussian σ)).prod
      (Measure.pi (fun _ : J ↦ circularGaussian σ))).map
        (fun p : (J → ℂ) × (J → ℂ) ↦
          c • gaussianRowAtAction a u p.1 + d • gaussianRowAtAction a v p.2) =
      (Measure.pi (fun _ : J ↦ circularGaussian σ)).map
        (gaussianRowAtAction a (c * u + d * v)) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let F (p : (J → ℂ) × (J → ℂ)) := c • p.1 + d • p.2
  let L := gaussianRowAtAction a (c * u + d * v)
  have hF : Measurable F := by unfold F; fun_prop
  have hL : Measurable L := by
    unfold L gaussianRowAtAction
    exact (continuous_gaussianRowResidual a).measurable.add measurable_const
  have hEq (p : (J → ℂ) × (J → ℂ)) :
      c • gaussianRowAtAction a u p.1 + d • gaussianRowAtAction a v p.2 = L (F p) := by
    have hR : gaussianRowResidual a (F p) =
        c • gaussianRowResidual a p.1 + d • gaussianRowResidual a p.2 := by
      change gaussianRowResidualLinear a (c • p.1 + d • p.2) = _
      rw [map_add, map_smul, map_smul]
      rfl
    unfold L gaussianRowAtAction
    rw [hR]
    funext j
    simp only [gaussianRowLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change (μ.prod μ).map (fun p ↦ c • gaussianRowAtAction a u p.1 +
    d • gaussianRowAtAction a v p.2) = μ.map L
  simp_rw [hEq]
  change (μ.prod μ).map (L ∘ F) = _
  rw [← Measure.map_map hL hF, map_gaussianRow_normalized_mix σ c d hcd]


/-- The real normalization of the two frozen row actions. -/
noncomputable def pencilRowNorm (f g : ℂ) : ℝ := Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)

theorem pencilRowNorm_pos {f g : ℂ} (h : f ≠ 0 ∨ g ≠ 0) : 0 < pencilRowNorm f g := by
  unfold pencilRowNorm
  exact Real.sqrt_pos.mpr (h.elim
    (fun hf ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hf)) (sq_nonneg _))
    (fun hg ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hg))))

/-- The pencil formed from the rows conditioned at `u` and `v` has the
physical transverse law and prescribed action `c * z`, where `c = v/N`. -/
theorem map_gaussianPinnedPencilRow (σ : ℝ≥0) (a : J → ℂ) (z u v : ℂ)
    (h : u - z ≠ 0 ∨ v ≠ 0) :
    let n : ℂ := (pencilRowNorm (u - z) v : ℝ)
    let c : ℂ := v / n
    let d : ℂ := -(u - z) / n
    ((Measure.pi (fun _ : J ↦ circularGaussian σ)).prod
      (Measure.pi (fun _ : J ↦ circularGaussian σ))).map
        (fun p : (J → ℂ) × (J → ℂ) ↦
          c • gaussianRowAtAction a u p.1 + d • gaussianRowAtAction a v p.2) =
      (Measure.pi (fun _ : J ↦ circularGaussian σ)).map (gaussianRowAtAction a (c * z)) := by
  intro n c d
  have hn := pencilRowNorm_pos h
  have hs : (pencilRowNorm (u - z) v)^2 = ‖u - z‖^2 + ‖v‖^2 :=
    Real.sq_sqrt (by positivity)
  have hcd : ‖c‖₊ ^ 2 + ‖d‖₊ ^ 2 = 1 := by
    apply NNReal.eq
    change ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1
    simp only [c, d, norm_div, norm_neg, div_pow, n, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn]
    rw [← add_div, add_comm, ← hs, div_self (pow_ne_zero _ hn.ne')]
  have hNZ : n ≠ 0 := by
    change ((pencilRowNorm (u - z) v : ℝ) : ℂ) ≠ 0
    exact_mod_cast hn.ne'
  have hAct : c * u + d * v = c * z := by
    dsimp only [c,d]
    field_simp
    ring
  simpa only [hAct] using map_gaussianRowAtAction_normalized_mix σ a u v c d hcd

end NHBandPoisson
