module

public import NHBandPoisson.PoissonColumnArc

/-! Section 6.2, (6.9). Each end map is controlled by the full
evaluation. Apply the directional estimate to the two maps separately,
using only the equations strictly inside the interval. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ} {w : ℂ} {ε B : ℝ}


/-- Divide the mean Hilbert–Schmidt bound in (6.7) by √W and
restrict to one of the two sets of boundary coordinates. -/
theorem poisson_arc_end_mean (hw : 0 < W) (hn : 2 ≤ n) (k : Fin n)
    (h : Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
      (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
        B * Real.sqrt W * ε^6) (b : Fin 2) :
    RevisedCoreEvaluation (openMatrixLaw W n) W (revisedCoreEndMap hn k w b) ε B := by
  have hs : 0 < Real.sqrt (W:ℝ) := by positivity
  let μ := openMatrixLaw W n
  let H := revisedCoreEvaluationNorm (W:=W) hn k w
  have he (X) : revisedCoreHS W (revisedCoreEndMap hn k w b X) ≤ H X / Real.sqrt W := by
    unfold revisedCoreHS H revisedCoreEvaluationNorm
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.sqrt_le_sqrt
    fin_cases b
    · exact le_add_of_nonneg_right (matrixSquareMass_nonneg _)
    · exact le_add_of_nonneg_left (matrixSquareMass_nonneg _)
  refine ⟨measurable_revisedCoreEndMap W hn k w b,?_⟩
  refine (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (he X)).trans ?_
  have hp : ∀ᵐ X ∂μ, 0 ≤ H X / Real.sqrt W :=
    .of_forall fun _ ↦ div_nonneg (Real.sqrt_nonneg _) hs.le
  rw [← ofReal_integral_eq_lintegral_ofReal (h.1.div_const (Real.sqrt W)) hp,
    integral_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hs).mpr
    (h.2.trans_eq (mul_right_comm _ _ _)))

variable {Q : Fin L → Fin L → Prop} [DecidableRel Q]

def poissonArcMass (Q : Fin L → Fin L → Prop) [DecidableRel Q]
    (i : Site W L) (a : Fin L) (w : ℂ) (X : BandMatrix W L) :=
  ‖poissonArcWindow Q a (revisedCoreColumn X w i)‖ / Real.sqrt W

def PoissonArcBound (A : RevisedCoreArc Q n) (hn : 2 ≤ n) (k : Fin n)
    (i : Site W L) (w : ℂ) (ε B : ℝ) : Prop :=
  let M (j : Fin n) := poissonArcMass Q i (A.block j) w
  revisedCoreAmbientLaw W Q {X | ε * (M (revisedCoreEndBlock hn 0) X +
    M (revisedCoreEndBlock hn 1) X) < M k X} ≤ ENNReal.ofReal (8*B*ε^3)

theorem poisson_arc_propagate (A : RevisedCoreArc Q n) (hn : 2 ≤ n) (k : Fin n)
    (i : Site W L) (hi : i.1 ∉ poissonArcInterior A) (hε : 0 < ε) (hB : 0 ≤ B)
    (hd : ∀ᵐ X ∂revisedCoreAmbientLaw W Q, (shiftedBandMatrix X w).det ≠ 0)
    (ha : PoissonArcActions (revisedCoreAmbientLaw W Q) Q w ε B)
    (he : PoissonArcEvaluation A W hn k w ε B) :
    PoissonArcBound A hn k i w ε B := by
  let a := A.block (revisedCoreEndBlock hn 0)
  let b := A.block (revisedCoreEndBlock hn 1)
  let V (c : Fin L) (X : BandMatrix W L) := poissonArcWindow Q c (revisedCoreColumn X w i)
  have hs (t : Fin 2) : poissonArcInterior A ⊆ {A.block (revisedCoreEndBlock hn t)}ᶜ := by
    rintro _ ⟨j,hj,rfl⟩ he'
    exact hj ((A.block.injective (show A.block j = A.block (revisedCoreEndBlock hn t) from he')).symm ▸
      revisedCoreEndBlock_end hn t)
  obtain ⟨U,D,hU,hD,mU,mD,hsol⟩ := he
  have h₀ := ha i a U (mU.tail hε) (hU.mono (hs 0))
  have h₁ := ha i b D (mD.tail hε) (hD.mono (hs 1))
  have hv : ∀ᵐ X ∂revisedCoreAmbientLaw W Q, ‖V (A.block k) X‖ ≤
      ‖(U X).toEuclideanLin (V a X)‖ + ‖(D X).toEuclideanLin (V b X)‖ := by
    filter_upwards [hd,hsol] with X hX hx
    have he : V (A.block k) X = (U X).toEuclideanLin (V a X) + (D X).toEuclideanLin (V b X) := by
      apply hx (revisedCoreColumn X w i)
      intro u hu
      have hu' : u ≠ i := fun he ↦ hi (he ▸ hu)
      rw [revisedCoreColumn_equations X w hX,ite_eq_right hu']
    rw [he]
    exact norm_add_le _ _
  have hsmall := RevisedCoreSmall.pair (z:=V (A.block k)) hε (by positivity) (by positivity) h₀ h₁ hv
  exact hsmall.normalized (Real.sqrt_nonneg W) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ (add_div _ _ _).symm) hε (by linarith)

end NHBandPoisson
