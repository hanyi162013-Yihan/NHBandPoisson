module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! A uniform second moment in the real coordinate gives compact
containment for probability measures with a compact spatial coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def spatialProbabilityMeasureSecondMomentBall {X : Type*} [MeasurableSpace X] (M : ℝ) :
    Set (ProbabilityMeasure (X × ℝ)) :=
  {P | Integrable (fun p ↦ p.2^2) (P : Measure (X × ℝ)) ∧
    (∫ p, p.2^2 ∂(P : Measure (X × ℝ))) ≤ M}

theorem isCompact_closure_spatialProbabilityMeasureSecondMomentBall
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace (X × ℝ)] {M : ℝ} (hM : 0 ≤ M) :
    IsCompact (closure (spatialProbabilityMeasureSecondMomentBall (X := X) M)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hTop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ ↦ by simp [hTop]⟩
  have hε₀ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  let C := (M+1)/ε.toReal
  have hC : 0 < C := div_pos (by positivity) hε₀
  let R := Real.sqrt C
  refine ⟨(univ : Set X) ×ˢ Icc (-R) R,isCompact_univ.prod isCompact_Icc,?_⟩
  rintro _ ⟨P,hP,rfl⟩
  let μ := (P : Measure (X × ℝ))
  let U := ((univ : Set X) ×ˢ Icc (-R) R)ᶜ
  have hSub : U ⊆ {p : X × ℝ | C ≤ p.2^2} := by
    intro p hp
    have h := lt_of_not_ge (show ¬ |p.2| ≤ R from fun h ↦ hp ⟨mem_univ _,abs_le.mp h⟩)
    change C ≤ p.2^2
    rw [← Real.sq_sqrt hC.le,← sq_abs p.2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h.le _
  have hMass := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) hC.le).trans
    (mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun p ↦ sq_nonneg p.2) hP.1 C)
  have hMass' : C*μ.real U ≤ M := hMass.trans hP.2
  have hEq : C*ε.toReal = M+1 := div_mul_cancel₀ _ hε₀.ne'
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hTop).mp
  change μ.real U ≤ ε.toReal
  apply (le_of_mul_le_mul_left ?_ hC)
  rw [hEq]
  exact hMass'.trans (le_add_of_nonneg_right zero_le_one)

end NHBandPoisson
