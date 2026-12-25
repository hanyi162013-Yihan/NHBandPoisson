module

public import NHBandPoisson.CrossoverConeClippedGramDrift
public import NHBandPoisson.CrossoverConeIsotropicGaussianGramDrift
public import NHBandPoisson.CrossoverConeCoupledGramSecondMoment
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The actual and isotropic Gram means have the same finite-dimensional
drift in Frobenius coordinates. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "I[" k "]" => Fin k × Fin k
local notation "E[" k "]" => EuclideanSpace ℂ I[k]

private theorem tendsto_euclidean_complex_of_re_im {J I : Type*} [Fintype I] {l : Filter J}
    {f : J → EuclideanSpace ℂ I} {v : EuclideanSpace ℂ I}
    (hr : ∀ i, Tendsto (fun j ↦ (f j i).re) l (𝓝 (v i).re))
    (hi : ∀ i, Tendsto (fun j ↦ (f j i).im) l (𝓝 (v i).im)) :
    Tendsto f l (𝓝 v) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ ℂ)
  let q := Complex.equivRealProdCLM
  have h (i : I) : Tendsto (fun j ↦ f j i) l (𝓝 (v i)) := by
    have hR : Tendsto (fun j ↦ q (f j i)) l (𝓝 (q (v i))) :=
      (hr i).prodMk_nhds (hi i)
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (q.symm.continuous.tendsto (q (v i))).comp hR
  have hE : Tendsto (fun j ↦ e (f j)) l (𝓝 (e v)) := tendsto_pi_nhds.mpr h
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto (e v)).comp hE

/-- Frobenius coordinates of the Gram increment. -/
@[expose] def crossoverConeFrobeniusGramDisplacement {k : ℕ} (A : M[k]) : E[k] :=
  crossoverConeFrobeniusCoordinates k (A*Aᴴ-1)

theorem measurable_crossoverConeFrobeniusGramDisplacement (k : ℕ) :
    Measurable (crossoverConeFrobeniusGramDisplacement (k := k)) := by
  apply (measurable_crossoverConeFrobeniusCoordinates k).comp
  apply Measurable.of_eval_matrix
  intro i j
  exact ((measurable_crossoverConeGramReadout k).eval_matrix (i := i) (j := j)).sub_const _

set_option maxHeartbeats 2600000 in
theorem tendsto_integral_crossoverFreeWeylClippedFactorLaw_frobenius_gram_drift (k : ℕ)
    {r : ℝ} (hr : 0 < r)
    (hI : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (crossoverConeFrobeniusGramDisplacement (k := k+1))
      (crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1])) :
    Tendsto (fun t ↦ t⁻¹ • ∫ A : M[k+1], crossoverConeFrobeniusGramDisplacement A
      ∂(crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1])) (𝓝[>] (0:ℝ))
      (𝓝 ((((k+1:ℕ):ℝ)/2) • crossoverConeFrobeniusCoordinates (k+1) 1)) := by
  let μ (t : ℝ) := (crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1])
  let F := crossoverConeFrobeniusCoordinates (k+1)
  let f := crossoverConeFrobeniusGramDisplacement (k := k+1)
  let n := ((k+1:ℕ):ℝ)/2
  have hTest (i j : Fin (k+1)) (ell : ℂ →L[ℝ] ℝ) :
      Tendsto (fun t ↦ ell ((t⁻¹ • ∫ A, f A ∂μ t) (i,j))) (𝓝[>] (0:ℝ))
        (𝓝 (ell ((n • F 1) (i,j)))) := by
    let ev := (EuclideanSpace.proj (i,j) : E[k+1] →L[ℂ] ℂ).restrictScalars ℝ
    let Q : M[k+1] →ₗ[ℝ] ℂ :=
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let l : M[k+1] →L[ℝ] ℝ := ell.comp Q.toContinuousLinearMap
    let P : E[k+1] →L[ℝ] ℝ := ell.comp ev
    have hApply (A : M[k+1]) : P (F A) = l A := by
      change ell (F A (i,j)) = ell (A i j)
      rw [crossoverConeFrobeniusCoordinates_apply_apply]
    have h := tendsto_integral_crossoverFreeWeylClippedFactorLaw_gram_drift k hr l
    have hLim : ell ((n • F 1) (i,j)) = n*l 1 := by
      change P (n • F 1) = _
      rw [map_smul,smul_eq_mul,hApply]
    rw [hLim]
    refine h.congr' ?_
    filter_upwards [hI] with t ht
    change (∫ A, l (A*Aᴴ-1) ∂μ t)/t = P (t⁻¹ • ∫ A, f A ∂μ t)
    rw [map_smul,smul_eq_mul,← P.integral_comp_comm ht,div_eq_inv_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun A ↦ (hApply (A*Aᴴ-1)).symm
  apply tendsto_euclidean_complex_of_re_im
  · rintro ⟨i,j⟩
    exact hTest i j Complex.reCLM
  · rintro ⟨i,j⟩
    exact hTest i j Complex.imCLM

theorem integrable_and_integral_crossoverConeIsotropicGaussianFactorLaw_frobenius_gram_drift (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    let μ := (crossoverConeIsotropicGaussianFactorLaw k ht : Measure M[k+1])
    Integrable (crossoverConeFrobeniusGramDisplacement (k := k+1)) μ ∧
      (∫ A : M[k+1], crossoverConeFrobeniusGramDisplacement A ∂μ) =
        ((((k+1:ℕ):ℝ)*t/2) • crossoverConeFrobeniusCoordinates (k+1) 1) := by
  intro μ
  let γ := crossoverCompactHermitianGaussian (k+1) 1
  let F := crossoverConeFrobeniusCoordinates (k+1)
  let f := crossoverConeFrobeniusGramDisplacement (k := k+1)
  let R := crossoverConeIsotropicGaussianFactor k ht
  let G (H : M[k+1]) := F (crossoverConeIsotropicGaussianStep t H-1)
  have hFG : f ∘ R = G := by
    funext H
    let Q : CrossoverPositiveCone (k+1) :=
      ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩
    change F ((crossoverPositiveConeCholeskyFactor k Q)*(crossoverPositiveConeCholeskyFactor k Q)ᴴ-1) = _
    rw [crossoverPositiveConeCholeskyFactor_gram]
  have hC (i : I[k+1]) : Integrable (fun H : M[k+1] ↦ G H i) γ := by
    rcases i with ⟨i,j⟩
    simp only [G,F,crossoverConeFrobeniusCoordinates_apply_apply]
    exact (integrable_and_integral_crossoverConeIsotropicGaussianStep_displacement_entry (k+1) ht.le i j).1
  have hm : Measurable f := measurable_crossoverConeFrobeniusGramDisplacement (k+1)
  have hR : Measurable R := measurable_crossoverConeIsotropicGaussianFactor k ht
  change Integrable f (γ.map R) ∧ (∫ A, f A ∂γ.map R) = _
  have hGI : Integrable G γ := Integrable.of_eval_piLp hC
  have hFI : Integrable f (γ.map R) :=
    (integrable_map_measure hm.aestronglyMeasurable hR.aemeasurable).mpr (hFG.symm ▸ hGI)
  have hIMap := integral_map (μ := γ) hR.aemeasurable hm.aestronglyMeasurable
  change (∫ A, f A ∂γ.map R) = (∫ H, (f ∘ R) H ∂γ) at hIMap
  rw [hFG] at hIMap
  refine ⟨hFI,hIMap.trans ?_⟩
  ext ⟨i,j⟩
  rw [eval_integral_piLp hC]
  simp only [G,F,PiLp.smul_apply,crossoverConeFrobeniusCoordinates_apply_apply,Complex.real_smul]
  exact (integrable_and_integral_crossoverConeIsotropicGaussianStep_displacement_entry (k+1) ht.le i j).2

end NHBandPoisson
