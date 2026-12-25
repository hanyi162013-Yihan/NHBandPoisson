module

public import NHBandPoisson.GinibreFrameClosingGaussianDensity

/-! The Euclidean real and imaginary coordinates carry exactly the
Lebesgue volume of the free complex shear row. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def ginibreComplexColumnRealificationEquiv (I : Type*) :
    (I → ℂ) ≃ᵐ EuclideanSpace ℝ (I × Fin 2) :=
  let e := MeasurableEquiv.piCongrRight (fun _ : I ↦ Complex.measurableEquivPi)
  let c := MeasurableEquiv.curry I (Fin 2) ℝ
  (e.trans c.symm).trans (MeasurableEquiv.toLp 2 ((I × Fin 2) → ℝ))

theorem ginibreComplexColumnRealificationEquiv_apply {I : Type*} [Fintype I] (z : I → ℂ) :
    ginibreComplexColumnRealificationEquiv I z=ginibreComplexVectorRealification z := by
  apply WithLp.ofLp_injective
  funext ⟨i,j⟩
  fin_cases j <;> rfl

theorem volume_preserving_ginibreComplexColumnRealificationEquiv (I : Type*) [Fintype I] :
    MeasurePreserving (ginibreComplexColumnRealificationEquiv I) := by
  let c := MeasurableEquiv.curry I (Fin 2) ℝ
  have h₁ := measurePreserving_pi (fun _ : I ↦ (volume : Measure ℂ))
    (fun _ : I ↦ (volume : Measure (Fin 2 → ℝ))) (fun _ ↦ Complex.volume_preserving_equiv_pi)
  have h₂ := (measurePreserving_curry_const (I:=I) (J:=Fin 2) (volume : Measure ℝ)).symm c
  exact (PiLp.volume_preserving_toLp (I × Fin 2)).comp (h₂.comp h₁)

def ginibreComplexRowRealificationEquiv (n k : ℕ) :
    (Fin n → Fin k → ℂ) ≃ᵐ EuclideanSpace ℝ ((Fin n × Fin k) × Fin 2) :=
  (MeasurableEquiv.curry (Fin n) (Fin k) ℂ).symm.trans
    (ginibreComplexColumnRealificationEquiv (Fin n × Fin k))

theorem ginibreComplexRowRealificationEquiv_apply {n k : ℕ} (z : Fin n → Fin k → ℂ) :
    ginibreComplexRowRealificationEquiv n k z=
      ginibreComplexVectorRealification (fun p : Fin n × Fin k ↦ z p.1 p.2) :=
  ginibreComplexColumnRealificationEquiv_apply _

theorem volume_preserving_ginibreComplexRowRealificationEquiv (n k : ℕ) :
    MeasurePreserving (ginibreComplexRowRealificationEquiv n k) :=
  (volume_preserving_ginibreComplexColumnRealificationEquiv _).comp
    ((measurePreserving_curry_const (I:=Fin n) (J:=Fin k) (volume : Measure ℂ)).symm _)

end NHBandPoisson
