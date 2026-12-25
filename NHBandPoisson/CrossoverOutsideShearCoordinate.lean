module

public import NHBandPoisson.CrossoverFrameHybridRankReadout
public import NHBandPoisson.CrossoverCubicRealRegressionExpansion

/-! Every real coordinate of the mixed frame is controlled by the
site power sums of the conditioned and unrestricted frames. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates k

theorem measurable_crossoverFrameComplexComponent (a : GinibreHermitianComponent k) :
    Measurable (fun x : X ↦ crossoverFrameComplexComponent x a) := by
  rcases a with i | (p | p)
  · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply p).comp measurable_snd
  · exact continuous_star.measurable.comp ((measurable_pi_apply p).comp measurable_snd)

theorem measurable_crossoverComplexRealPart (d : Fin 2) : Measurable (crossoverComplexRealPart d) := by
  unfold crossoverComplexRealPart
  by_cases hd : d = 0
  · simpa only [hd, ite_true] using Complex.continuous_re.measurable
  · simpa only [ite_eq_right hd] using Complex.continuous_im.measurable

theorem measurable_crossoverFrameCubicOutsideShearRow (row : ℕ) :
    Measurable (fun p : X × X ↦ crossoverFrameCubicOutsideShearRow row p.1 p.2) := by
  apply measurable_fst.fst.prodMk
  apply Measurable.of_eval
  intro p
  change Measurable (fun z : X × X ↦ if p.2.val.val < row then z.1.2 p
    else if row < p.2.val.val then z.2.2 p else 0)
  have h₁ : Measurable (fun z : X × X ↦ z.1.2 p) := (measurable_pi_apply p).comp measurable_fst.snd
  have h₂ : Measurable (fun z : X × X ↦ z.2.2 p) := (measurable_pi_apply p).comp measurable_snd.snd
  by_cases h : p.2.val.val < row
  · simp only [ite_eq_left h]
    exact h₁
  · by_cases h' : row < p.2.val.val
    · simp only [ite_eq_right h, ite_eq_left h']
      exact h₂
    · simp only [ite_eq_right h, ite_eq_right h']
      exact measurable_const

theorem sq_crossoverComplexRealPart_component_le_sitePowerSum (x : X) (s : ℝ)
    (a : GinibreHermitianComponent k) (d : Fin 2) :
    (s * crossoverComplexRealPart d (crossoverFrameComplexComponent x a)) ^ 2 ≤
      crossoverFrameSitePowerSum s 2 x := by
  have hDiag (i : Fin k) : (s * x.1 i) ^ 2 ≤ crossoverFrameSitePowerSum s 2 x := by
    unfold crossoverFrameSitePowerSum
    rw [← sq_abs (s * x.1 i)]
    exact (Finset.single_le_sum (f := fun i : Fin k ↦ |s * x.1 i| ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hShear (p : FlagLowerEntry k) :
      (s * crossoverComplexRealPart d (x.2 p)) ^ 2 ≤ crossoverFrameSitePowerSum s 2 x := by
    let a : FlagLowerEntry k × Fin 2 := (p, d)
    have h := Finset.single_le_sum (f := fun a : FlagLowerEntry k × Fin 2 ↦
      |s * ginibreComplexVectorRealification x.2 a| ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    unfold crossoverFrameSitePowerSum
    refine (show (s * crossoverComplexRealPart d (x.2 p)) ^ 2 ≤ _ from ?_).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [← sq_abs (s * crossoverComplexRealPart d (x.2 p))]
    exact h
  rcases a with i | (p | p)
  · by_cases hd : d = 0
    · simpa [crossoverComplexRealPart, crossoverFrameComplexComponent, hd] using hDiag i
    · simp [crossoverComplexRealPart, crossoverFrameComplexComponent, hd,
        crossoverFrameSitePowerSum_nonneg]
  · exact hShear p
  · by_cases hd : d = 0
    · simpa [crossoverComplexRealPart, crossoverFrameComplexComponent, hd] using hShear p
    · simpa [crossoverComplexRealPart, crossoverFrameComplexComponent, hd, mul_neg, neg_sq] using hShear p

theorem sq_crossoverOutsideShearCoordinate_le (row : ℕ) (x y : X) (s : ℝ)
    (a : GinibreHermitianComponent k) (d : Fin 2) :
    (s * crossoverComplexRealPart d
      (crossoverFrameComplexComponent (crossoverFrameCubicOutsideShearRow row x y) a)) ^ 2 ≤
      crossoverFrameSitePowerSum s 2 x + crossoverFrameSitePowerSum s 2 y := by
  have hX := (sq_crossoverComplexRealPart_component_le_sitePowerSum x s a d).trans
    (le_add_of_nonneg_right (crossoverFrameSitePowerSum_nonneg s 2 y))
  have hY := (sq_crossoverComplexRealPart_component_le_sitePowerSum y s a d).trans
    (le_add_of_nonneg_left (crossoverFrameSitePowerSum_nonneg s 2 x))
  rcases a with i | (p | p)
  · exact hX
  all_goals
    by_cases h : p.2.val.val < row
    · simpa [crossoverFrameComplexComponent, crossoverFrameCubicOutsideShearRow, h] using hX
    · by_cases h' : row < p.2.val.val
      · simpa [crossoverFrameComplexComponent, crossoverFrameCubicOutsideShearRow, h, h'] using hY
      · simp [crossoverFrameComplexComponent, crossoverFrameCubicOutsideShearRow, h, h',
          crossoverComplexRealPart, add_nonneg (crossoverFrameSitePowerSum_nonneg s 2 x)
            (crossoverFrameSitePowerSum_nonneg s 2 y)]

end NHBandPoisson
