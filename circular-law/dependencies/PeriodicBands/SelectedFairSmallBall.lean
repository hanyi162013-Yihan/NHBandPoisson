module

public import PeriodicBands.FairSmallBallSupport

/-! # Conditional fair-choice concentration after fixing selectors and pairs

The selector, both endpoints, all unselected values, coefficients and shift
are fixed before exposing the independent fair bits. The estimate depends
only on how many coordinates were selected and the common separation.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def selectedCoordinateSet {ι : Type*} [Fintype ι] (σ : ι → Bool) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => σ i = true)

def selectedFairSum {ι : Type*} [Fintype ι] (a xpos xneg y : ι → ℝ)
    (σ ε : ι → Bool) : ℝ :=
  ∑ i, a i * (if σ i then (if ε i then xpos i else xneg i) else y i)

def selectedFairIncrement {ι : Type*} (a xpos xneg : ι → ℝ) (σ : ι → Bool) : ι → ℝ :=
  fun i => if σ i then a i * (xpos i - xneg i) else 0

def selectedFairShift {ι : Type*} [Fintype ι] (a xneg y : ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∑ i, a i * (if σ i then xneg i else y i)

theorem selectedFairSum_affine {ι : Type*} [Fintype ι] (a xpos xneg y : ι → ℝ)
    (σ ε : ι → Bool) : selectedFairSum a xpos xneg y σ ε =
      selectedFairShift a xneg y σ + EllipticLaw.sampledMass (selectedFairIncrement a xpos xneg σ) ε := by
  simp only [selectedFairSum, selectedFairShift, EllipticLaw.sampledMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : σ i <;> cases he : ε i <;>
    simp [selectedFairIncrement, hs, he, EllipticLaw.bernoulliBit] <;> ring

theorem selected_fair_scalar_smallBall {ι : Type*} [Fintype ι]
    (a xpos xneg y : ι → ℝ) (σ : ι → Bool) {u β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (ha : ∀ i, β ≤ |a i|)
    (hSep : ∀ i, δ ≤ xpos i - xneg i) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ε | |selectedFairSum a xpos xneg y σ ε - u| < β * δ / 2} ≤
      Real.sqrt 2 / Real.sqrt ((selectedCoordinateSet σ).card + 1) := by
  classical
  have hSupp (i : ι) (hi : i ∉ selectedCoordinateSet σ) : selectedFairIncrement a xpos xneg σ i = 0 := by
    have hσ : σ i = false := by
      simpa [selectedCoordinateSet] using hi
    simp [selectedFairIncrement, hσ]
  have hInc (i : ι) (hi : i ∈ selectedCoordinateSet σ) : β * δ ≤ |selectedFairIncrement a xpos xneg σ i| := by
    have hσ : σ i = true := (Finset.mem_filter.mp hi).2
    simp [selectedFairIncrement, hσ, abs_mul,
      abs_of_nonneg (hδ.le.trans (hSep i))]
    exact mul_le_mul (ha i) (hSep i) hδ.le (abs_nonneg _)
  have hBound := signed_fair_scalar_smallBall_supported (selectedFairIncrement a xpos xneg σ)
    (selectedCoordinateSet σ) hSupp (u := u - selectedFairShift a xneg y σ) (mul_pos hβ hδ) hInc
  have hSet : {ε | |selectedFairSum a xpos xneg y σ ε - u| < β * δ / 2} =
      {ε | |EllipticLaw.sampledMass (selectedFairIncrement a xpos xneg σ) ε -
        (u - selectedFairShift a xneg y σ)| < β * δ / 2} := by
    ext ε
    change |selectedFairSum a xpos xneg y σ ε - u| < β * δ / 2 ↔
      |EllipticLaw.sampledMass (selectedFairIncrement a xpos xneg σ) ε -
        (u - selectedFairShift a xneg y σ)| < β * δ / 2
    rw [selectedFairSum_affine]
    have hArg : selectedFairShift a xneg y σ +
        EllipticLaw.sampledMass (selectedFairIncrement a xpos xneg σ) ε - u =
        EllipticLaw.sampledMass (selectedFairIncrement a xpos xneg σ) ε -
          (u - selectedFairShift a xneg y σ) := by ring
    rw [hArg]
  rw [hSet]
  exact hBound

end PeriodicBands
