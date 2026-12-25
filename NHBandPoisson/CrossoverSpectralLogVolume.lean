module

public import NHBandPoisson.CrossoverConeWeylDenominator
public import NHBandPoisson.GinibreHermitianWeylVolume
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The componentwise exponential takes flat logarithmic spectral coordinates
to all positive eigenvalues with Jacobian equal to their product. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_crossoverSpectralExp (k : ℕ) (f : (Fin k→ℝ)→ℝ≥0∞) :
    (∫⁻ y in {y : Fin k→ℝ | ∀ i,0<y i}, f y)=
      ∫⁻ x : Fin k→ℝ, ENNReal.ofReal (Real.exp (∑ i,x i))*f (fun i ↦ Real.exp (x i)) := by
  let E (x : Fin k→ℝ) (i : Fin k) := Real.exp (x i)
  let D (x : Fin k→ℝ) := ContinuousLinearMap.pi (fun i ↦
    Real.exp (x i) • (ContinuousLinearMap.proj i : (Fin k→ℝ) →L[ℝ] ℝ))
  have hInj : Function.Injective E := fun _ _ h ↦ funext fun i ↦ Real.exp_injective (congrFun h i)
  have hDeriv (x : Fin k→ℝ) : HasFDerivAt E (D x) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hProj : HasFDerivAt (fun y : Fin k→ℝ ↦ y i)
        (ContinuousLinearMap.proj i : (Fin k→ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply (𝕜:=ℝ) i x
    exact (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hProj
  have hImage : E '' (Set.univ : Set (Fin k→ℝ))={y | ∀ i,0<y i} := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact fun _ ↦ Real.exp_pos _
    · intro hy
      exact ⟨fun i ↦ Real.log (y i),Set.mem_univ _,funext fun i ↦ Real.exp_log (hy i)⟩
  have hDet (x : Fin k→ℝ) : (D x).det=Real.exp (∑ i,x i) := by
    let P (i : Fin k) : ℝ→ₗ[ℝ] ℝ := Real.exp (x i) • LinearMap.id
    have hLin : (D x).toLinearMap=LinearMap.pi (fun i ↦ (P i).comp (LinearMap.proj i)) := by
      ext y i
      rfl
    change (D x).toLinearMap.det=_
    rw [hLin,LinearMap.det_pi,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    simp [P]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure (Fin k→ℝ))
    MeasurableSet.univ (fun x _ ↦ (hDeriv x).hasFDerivWithinAt) hInj.injOn f
  rw [hImage,Measure.restrict_univ] at h
  simpa only [hDet,abs_of_pos (Real.exp_pos _),E] using h

theorem crossoverSpectralExp_weylVolumeWeight (k : ℕ) (x : Fin k→ℝ) :
    Real.exp (∑ i,x i)*((∏ i,Real.exp (x i))^k)⁻¹*
      ginibreWeylGaussianWeight (fun i ↦ Real.exp (x i))=crossoverConeWeylDenominator x^2 := by
  let s := ∑ i,x i
  rw [crossoverConeWeylDenominator_eq_vandermonde,ginibreWeylGaussianWeight,
    ← Real.exp_sum,mul_pow,← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,
    ← Real.exp_nat_mul]
  congr 2
  unfold ginibreWeylFrequencyCenter
  ring

end NHBandPoisson
