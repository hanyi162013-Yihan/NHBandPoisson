module

public import PeriodicBands.ComplexPrincipalUpperLossArea
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # The actual reverse loss remains area/(2N) after any independent random common exterior -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem complex_principal_block_measurable {Ω : Type*} [MeasurableSpace Ω] {w m : ℕ}
    (θ : Fin w → Fin w → ℂ) (x : Ω → Fin w → Fin w → ℂ)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hx : Measurable x)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) :
    Measurable (fun q => Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B q) (C q) (E q)) := by
  have hNoise := (complex_rectangular_noise_continuous θ).measurable.comp hx
  apply Measurable.of_eval_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hNoise.eval_matrix
  · exact hB.eval_matrix
  · exact hC.eval_matrix
  · exact hE.eval_matrix

theorem complex_random_principal_upper_loss_measurable {Ω : Type*} [MeasurableSpace Ω]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m) (θ : Fin w → Fin w → ℂ)
    (x : Ω → Fin w → Fin w → ℂ) (B : Ω → Matrix (Fin w) (Fin m) ℂ)
    (C : Ω → Matrix (Fin m) (Fin w) ℂ) (E : Ω → Matrix (Fin m) (Fin m) ℂ) (z : Ω → ℂ)
    (hx : Measurable x) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) (hz : Measurable z) :
    Measurable (fun q => max 0 (normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B q) (C q) (E q)) (z q) -
      complexPrincipalLogMeanCenter θ (B q) (C q) (E q) (z q))) := by
  have hFull : Measurable (fun q => Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B q) (C q) (E q)) :=
    complex_principal_block_measurable θ x B C E hx hB hC hE
  have hu := (normalizedLogDet_joint_measurable (ι := Fin w ⊕ Fin m)).comp (hFull.prodMk hz)
  have hCenter := complex_principal_log_mean_center_composition_measurable hw hm θ B C E z hB hC hE hz
  exact measurable_const.max (hu.sub hCenter)

theorem complex_random_principal_square_upper_loss_area {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (s : Set ℂ) (hs : volume s ≠ ∞) :
    let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let L := fun q : (Ω × (Fin w → Fin w → ℂ)) × ℂ =>
      max 0 (normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ q.1.2) (B q.1.1) (C q.1.1) (E q.1.1)) q.2 -
        complexPrincipalLogMeanCenter θ (B q.1.1) (C q.1.1) (E q.1.1) q.2)
    Integrable L ((ρ.prod ν).prod (volume.restrict s)) ∧
      (∫ q, L q ∂(ρ.prod ν).prod (volume.restrict s)) ≤ volume.real s / (2 * (w + m : ℕ)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let a := (volume : Measure ℂ).restrict s
  let F := fun q : Ω × ((Fin w → Fin w → ℂ) × ℂ) =>
    max 0 (normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ q.2.1) (B q.1) (C q.1) (E q.1)) q.2.2 -
      complexPrincipalLogMeanCenter θ (B q.1) (C q.1) (E q.1) q.2.2)
  have hF : Measurable F := complex_random_principal_upper_loss_measurable hw hm θ
    (fun q : Ω × ((Fin w → Fin w → ℂ) × ℂ) => q.2.1)
    (fun q => B q.1) (fun q => C q.1) (fun q => E q.1) (fun q => q.2.2)
    (measurable_fst.comp measurable_snd) (hB.comp measurable_fst) (hC.comp measurable_fst)
    (hE.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have hFib : ∀ᵐ q ∂ρ, Integrable (fun r => F (q, r)) (ν.prod a) ∧
      (∫ r, F (q, r) ∂ν.prod a) ≤ volume.real s / (2 * (w + m : ℕ)) :=
    ae_of_all ρ (fun q => complex_principal_square_upper_loss_area hw laws θ hell hU hθ (B q) (C q) (E q) s hs)
  have h := integrable_nonnegative_prod_of_integrable_fiber_bound ρ (ν.prod a) hF
    (fun q => le_max_left _ _) (fun _ => volume.real s / (2 * (w + m : ℕ))) (integrable_const _) hFib
  have hBound : (∫ q, F q ∂ρ.prod (ν.prod a)) ≤ volume.real s / (2 * (w + m : ℕ)) := by
    simpa only [integral_const, probReal_univ, one_smul] using h.2
  have hAssoc := measurePreserving_prodAssoc ρ ν a
  have hInt := hAssoc.integrable_comp_of_integrable h.1
  have hEq := integral_comp_measurePreserving hAssoc hF.aestronglyMeasurable
  refine ⟨hInt, ?_⟩
  exact hEq.trans_le hBound

end PeriodicBands
