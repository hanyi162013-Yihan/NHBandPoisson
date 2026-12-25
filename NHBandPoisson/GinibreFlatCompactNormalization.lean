module

public import NHBandPoisson.GinibreFlatGaussianModeEvaluation

/-! The flat compact partition function equals the factorial ratio in Lemma 11.26. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate NNReal

namespace NHBandPoisson

set_option maxHeartbeats 2800000 in
theorem integral_ginibreFlatGaussian_eq_factorial (l k n : ℕ) :
    (∫ g : Fin (l+1) × (Fin k × Fin k) → ℂ, ginibreFlatGaussianProduct (l+1) k n g
      ∂Measure.pi (fun _ ↦ circularGaussian (1/2))) =
      ((((l+1:ℕ):ℂ))⁻¹)^(k*n*(l+1))*(ginibreFlatFactorialMoment (n*(l+1)) k:ℂ) := by
  let F := Fin k
  let Site := Fin (l+1)
  let P := F × F
  let V := Fin l × P
  let M := Matrix F F ℂ
  let A := Matrix P Site ℂ
  let μ := circularGaussianRowArrayLaw F F (1/2)
  let ν := Measure.pi (fun _ : V ↦ circularGaussian (1/2))
  let ρ := circularGaussianRowArrayLaw P Site (1/2)
  let H : A → ℂ := ginibreFlatGaussianEval (l:=l) (k:=k) n
  let D (p : M × (V → ℂ)) := ginibreFlatFourierRotate l (ginibreAssembleSiteModes p.1 p.2)
  have hRows := measurePreserving_ginibreFlatGaussianRows (l:=l) (k:=k) (1/2)
  have hModes : MeasurePreserving D (μ.prod ν) ρ :=
    (measurePreserving_ginibreFlatFourierRotate l (I:=P) (1/2)).comp
      (measurePreserving_ginibreAssembleSiteModes (l:=l) (k:=k) (1/2))
  have hInt' : Integrable H ρ :=
    (hRows.integrable_comp (continuous_ginibreFlatGaussianEval n).aestronglyMeasurable).mp
      (integrable_ginibreFlatGaussianProduct (l+1) k n)
  have hInt : Integrable (fun p ↦ H (D p)) (μ.prod ν) :=
    hModes.integrable_comp_of_integrable hInt'
  have hH : Continuous H := continuous_ginibreFlatGaussianEval n
  have h₁ : (∫ g, ginibreFlatGaussianProduct (l+1) k n g
      ∂Measure.pi (fun _ ↦ circularGaussian (1/2)))=(∫ x, H x ∂ρ) := by
    change (∫ g, H (ginibreFlatGaussianRows g) ∂(Measure.pi fun _ ↦ circularGaussian (1/2)))=_
    have hmap : (Measure.pi (fun _ : Site × P ↦ circularGaussian (1/2))).map
        (ginibreFlatGaussianRows (l:=l) (k:=k))=ρ := hRows.map_eq
    rw [← hmap]
    exact (integral_map hRows.measurable.aemeasurable hH.aestronglyMeasurable).symm
  have h₂ : (∫ x, H x ∂ρ)=(∫ p, H (D p) ∂μ.prod ν) := by
    rw [← hModes.map_eq]
    exact integral_map hModes.measurable.aemeasurable hH.aestronglyMeasurable
  have hEval (x : M) : (∫ z, H (D (x,z)) ∂ν) =
      ((((l+1:ℕ):ℂ))⁻¹)^(k*n*(l+1))*((xᴴ).det*x.det)^(n*(l+1)) :=
    integral_ginibreFlatGaussianModeEvaluation n x (1/2)
  calc
    _ = ∫ x, H x ∂ρ := h₁
    _ = ∫ p, H (D p) ∂μ.prod ν := h₂
    _ = ∫ x, ∫ z, H (D (x,z)) ∂ν ∂μ := integral_prod _ hInt
    _ = _ := by
      rw [show (fun x : M ↦ ∫ z, H (D (x,z)) ∂ν) = _ from funext hEval,
        integral_const_mul]
      exact congrArg ((((l+1:ℕ):ℂ))⁻¹^(k*n*(l+1))*·)
        (integral_ginibreFlatGramDeterminant k (n*(l+1)))

theorem ginibreFlatCompactNormalization_eq_factorialRatio (l k n : ℕ) :
    ginibreFlatCompactNormalization (l+1) k n =
      (ginibreFlatCompactFactorialRatio n (l+1) k:ℂ) := by
  have h₁ := integral_ginibreFlatGaussian_eq_radial_mul_compact (l+1) k n
  have h₂ := integral_ginibreFlatGaussian_eq_factorial l k n
  have h := h₁.symm.trans h₂
  have hM : (ginibreFlatFactorialMoment n k:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ginibreFlatFactorialMoment_pos n k).ne'
  have hL : (((l+1:ℕ):ℂ))≠0 := by exact_mod_cast Nat.succ_ne_zero l
  apply mul_left_cancel₀ (pow_ne_zero _ hM)
  rw [h]
  unfold ginibreFlatCompactFactorialRatio
  push_cast
  rw [inv_pow]
  field_simp

end NHBandPoisson
