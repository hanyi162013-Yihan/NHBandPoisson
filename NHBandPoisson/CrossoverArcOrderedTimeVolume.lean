module

public import NHBandPoisson.CrossoverArcOrderedTimeIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The chronological simplex has its factorial volume in every degree. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem integral_one_crossoverArcOrderedTimeSimplex (n : ℕ) {t : ℝ} (ht : 0≤t) :
    (∫ _ in crossoverArcOrderedTimeSimplex n 0 t,(1:ℝ))=t^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero =>
    have h : crossoverArcOrderedTimeSimplex 0 0 t=univ := by
      ext x
      simp [crossoverArcOrderedTimeSimplex,Monotone]
    rw [h,Measure.restrict_univ]
    change (∫ _ : Fin 0→ℝ, (1:ℝ) ∂Measure.pi (fun _ : Fin 0 ↦ volume))=_
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume:Measure ℝ)) 0,integral_dirac]
    simp
  | succ n ih =>
    have hI : IntegrableOn (fun _ : Fin (n+1)→ℝ ↦ (1:ℝ)) (crossoverArcOrderedTimeSimplex (n+1) 0 t) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set
        (crossoverArcOrderedTimeSimplex_subset_cube _ _ _)
    rw [crossoverArc_integral_orderedTimeSimplex_snoc ht _ hI]
    have hEq :
        (∫ s in (0:ℝ)..t, ∫ _ in crossoverArcOrderedTimeSimplex n 0 s,(1:ℝ)) =
          ∫ s in (0:ℝ)..t, s^n/(n.factorial:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact ih hs.1
    rw [hEq,intervalIntegral.integral_div,integral_pow,zero_pow (Nat.succ_ne_zero n),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [div_div]

theorem measureReal_crossoverArcOrderedTimeSimplex (n : ℕ) {t : ℝ} (ht : 0≤t) :
    (volume : Measure (Fin n→ℝ)).real (crossoverArcOrderedTimeSimplex n 0 t)=t^n/(n.factorial:ℝ) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using integral_one_crossoverArcOrderedTimeSimplex n ht

end NHBandPoisson
