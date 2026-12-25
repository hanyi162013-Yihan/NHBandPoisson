module

public import NHBandPoisson.KernelSphereCofactorAverage

/-! Integrate the two cofactor branches against the law of the
distinguished squared coordinate. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate

namespace NHBandPoisson

noncomputable def kernelThetaLaw (n : ℕ) : Measure ℝ :=
  (kernelSphereLaw (Fin (n+1))).map (fun o ↦ ‖o 0‖^2)

instance (n : ℕ) : IsProbabilityMeasure (kernelThetaLaw n) := by
  unfold kernelThetaLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun o : Fin (n+1) → ℂ ↦ ‖o 0‖^2) from by fun_prop).aemeasurable).mpr inferInstance

theorem ae_kernelThetaLaw_bounds (n : ℕ) :
    ∀ᵐ θ ∂kernelThetaLaw n, 0 ≤ θ ∧ θ ≤ 1 := by
  have hθ : Measurable (fun o : Fin (n+1) → ℂ ↦ ‖o 0‖^2) := by fun_prop
  have hS : MeasurableSet {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1} := measurableSet_Icc
  rw [kernelThetaLaw,ae_map_iff hθ.aemeasurable hS]
  filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin (n+1))] with o ho
  refine ⟨sq_nonneg _, ?_⟩
  have h : ‖o 0‖^2 ≤ ∑ j, ‖o j‖^2 := Finset.single_le_sum
    (f := fun i : Fin (n+1) ↦ ‖o i‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  exact h.trans_eq ho

/-- Phase averaging in the orientation of row cofactor contractions. -/
theorem lintegral_kernelTheta_cofactor {n : ℕ} (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (a : Fin (n+1) → ℂ) :
    (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖∑ j, a j * o j‖^2)
      ∂kernelSphereLaw (Fin (n+1))) =
      ∫⁻ θ, g θ * (ENNReal.ofReal θ * ENNReal.ofReal (‖a 0‖^2) +
        ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) * ENNReal.ofReal (∑ j : Fin n, ‖a j.succ‖^2))
        ∂kernelThetaLaw n := by
  let ν := kernelSphereLaw (Fin (n+1))
  have hθ : Measurable (fun o : Fin (n+1) → ℂ ↦ ‖o 0‖^2) := by fun_prop
  have hM : Measurable (fun θ : ℝ ↦ g θ * (ENNReal.ofReal θ * ENNReal.ofReal (‖a 0‖^2) +
      ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) * ENNReal.ofReal (∑ j : Fin n, ‖a j.succ‖^2))) := by
    exact hg.mul (by fun_prop)
  have he (o : Fin (n+1) → ℂ) : ‖∑ j, a j * o j‖ = ‖∑ j, conj (o j) * conj (a j)‖ := by
    rw [← Complex.norm_conj (∑ j, a j * o j), map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,mul_comm]
  simp_rw [he]
  rw [lintegral_kernelSphere_cofactorAverage g hg (fun j ↦ conj (a j)),
    kernelThetaLaw,lintegral_map hM hθ]
  simp only [Complex.norm_conj]
  let d := ENNReal.ofReal (‖a 0‖^2)
  let s := ENNReal.ofReal (∑ j : Fin n, ‖a j.succ‖^2) * (n : ℝ≥0∞)⁻¹
  let L (o : Fin (n+1) → ℂ) := d * (g (‖o 0‖^2) * ENNReal.ofReal (‖o 0‖^2))
  let R (o : Fin (n+1) → ℂ) := s * (g (‖o 0‖^2) * ENNReal.ofReal (1-‖o 0‖^2))
  have hL : Measurable (fun o : Fin (n+1) → ℂ ↦ g (‖o 0‖^2) * ENNReal.ofReal (‖o 0‖^2)) :=
    (hg.comp hθ).mul (by fun_prop)
  have hR : Measurable (fun o : Fin (n+1) → ℂ ↦ g (‖o 0‖^2) * ENNReal.ofReal (1-‖o 0‖^2)) :=
    (hg.comp hθ).mul (by fun_prop)
  have h (o : Fin (n+1) → ℂ) : g (‖o 0‖^2) * (ENNReal.ofReal (‖o 0‖^2) * d +
      ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-‖o 0‖^2)) * ENNReal.ofReal (∑ j : Fin n, ‖a j.succ‖^2)) =
      L o + R o := by
    unfold L R s
    rw [mul_add]
    ac_rfl
  refine Eq.trans ?_ (lintegral_congr h).symm
  change _ = ∫⁻ o, L o + R o ∂ν
  have hmL : Measurable L := measurable_const.mul hL
  rw [lintegral_add_left hmL R]
  unfold L R
  rw [lintegral_const_mul _ hL,lintegral_const_mul _ hR]

/-- The two-branch cofactor law after taking the independent expectation
over the sampled tangent matrix. -/
theorem lintegral_kernelTheta_cofactor_expectation {n : ℕ} {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [SFinite ν] (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {a : T → Fin (n+1) → ℂ} (ha : Measurable a) :
    (∫⁻ o, g (‖o 0‖^2) *
       (∫⁻ A, ENNReal.ofReal (‖∑ j, a A j * o j‖^2) ∂ν) ∂kernelSphereLaw (Fin (n+1))) =
      ∫⁻ θ, g θ * (ENNReal.ofReal θ * (∫⁻ A, ENNReal.ofReal (‖a A 0‖^2) ∂ν) +
        ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) *
          ∫⁻ A, ENNReal.ofReal (∑ j : Fin n, ‖a A j.succ‖^2) ∂ν) ∂kernelThetaLaw n := by
  let P := Fin (n+1) → ℂ
  let D (A : T) := ENNReal.ofReal (‖a A 0‖^2)
  let S (A : T) := ENNReal.ofReal (∑ j : Fin n, ‖a A j.succ‖^2)
  let B (θ : ℝ) := ENNReal.ofReal θ
  let C (θ : ℝ) := (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)
  have hA (j : Fin (n+1)) : Measurable (fun A ↦ a A j) := (measurable_pi_apply j).comp ha
  have hD : Measurable D := ENNReal.measurable_ofReal.comp ((hA 0).norm.pow_const 2)
  have hS : Measurable S := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ (fun j _ ↦ (hA (Fin.succ j)).norm.pow_const 2))
  have hB : Measurable B := ENNReal.measurable_ofReal
  have hC : Measurable C := by unfold C; fun_prop
  have hθ : Measurable (fun o : P ↦ ‖o 0‖^2) := by fun_prop
  let G (p : P × T) := ENNReal.ofReal (‖∑ j, a p.2 j * p.1 j‖^2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((Finset.measurable_sum _ (fun j _ ↦ ((hA j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst))).norm.pow_const 2)
  have hGg : Measurable (fun p : P × T ↦ g (‖p.1 0‖^2) * G p) :=
    (hg.comp (hθ.comp measurable_fst)).mul hG
  have hfirst (o : P) : g (‖o 0‖^2) * (∫⁻ A, G (o,A) ∂ν) =
      ∫⁻ A, g (‖o 0‖^2) * G (o,A) ∂ν := by
    have hm : Measurable (fun A : T ↦ G (o,A)) := by
      change Measurable (G ∘ (fun A : T ↦ (o,A)))
      exact hG.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_const_mul _ hm).symm
  have hbranch : Measurable (fun p : T × ℝ ↦ g p.2 * (B p.2 * D p.1 + C p.2 * S p.1)) :=
    (hg.comp measurable_snd).mul (((hB.comp measurable_snd).mul (hD.comp measurable_fst)).add
      ((hC.comp measurable_snd).mul (hS.comp measurable_fst)))
  change (∫⁻ o, g (‖o 0‖^2) * (∫⁻ A, G (o,A) ∂ν) ∂kernelSphereLaw (Fin (n+1))) = _
  simp_rw [hfirst]
  rw [lintegral_lintegral_swap (f := fun o A ↦ g (‖o 0‖^2) * G (o,A)) hGg.aemeasurable]
  have hv (A : T) :
      (∫⁻ o, g (‖o 0‖^2) * G (o,A) ∂kernelSphereLaw (Fin (n+1))) =
        ∫⁻ θ, g θ * (B θ * D A + C θ * S A) ∂kernelThetaLaw n :=
    lintegral_kernelTheta_cofactor g hg (a A)
  refine (lintegral_congr hv).trans ?_
  rw [lintegral_lintegral_swap (f := fun A θ ↦ g θ * (B θ * D A + C θ * S A)) hbranch.aemeasurable]
  apply lintegral_congr
  intro θ
  have h1 : Measurable (fun A : T ↦ B θ * D A) := measurable_const.mul hD
  have h2 : Measurable (fun A : T ↦ C θ * S A) := measurable_const.mul hS
  have h : Measurable (fun A : T ↦ B θ * D A + C θ * S A) := h1.add h2
  rw [lintegral_const_mul _ h]
  change g θ * (∫⁻ A, B θ * D A + C θ * S A ∂ν) = _
  rw [lintegral_add_left h1 (fun A ↦ C θ * S A),lintegral_const_mul _ hD,lintegral_const_mul _ hS]

end NHBandPoisson
