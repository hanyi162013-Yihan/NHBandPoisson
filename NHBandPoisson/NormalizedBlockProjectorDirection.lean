module

public import NHBandPoisson.BlockMaximizerCoordinate
public import NHBandPoisson.PeriodicFamilyAnchorLaw
public import NHBandPoisson.JointProjectiveReference
public import NHBandPoisson.BlockEigenlineShareCovariance

/-! A line projector gives a measurable normalized vector in a positive
block by selecting a column with maximal diagonal entry. -/

@[expose] public section

noncomputable section

open MeasureTheory Function Set
open scoped Matrix ComplexConjugate

namespace NHBandPoisson

def firstBlockMassMaximizerIndex {n : ℕ} (f : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (exists_firstBlockMassMaximizer (Nat.succ_pos n) f).choose

theorem isFirstBlockMassMaximizer_firstBlockMassMaximizerIndex {n : ℕ} (f : Fin (n + 1) → ℝ) :
    IsFirstBlockMassMaximizer f (firstBlockMassMaximizerIndex f) :=
  (exists_firstBlockMassMaximizer (Nat.succ_pos n) f).choose_spec

theorem measurable_firstBlockMassMaximizerIndex (n : ℕ) :
    Measurable (firstBlockMassMaximizerIndex (n := n)) := by
  apply measurable_to_countable'
  intro b
  have hMax (j : Fin (n + 1)) : MeasurableSet {f : Fin (n + 1) → ℝ | IsBlockMassMaximizer f j} := by
    unfold IsBlockMassMaximizer
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have hSet : {f | firstBlockMassMaximizerIndex f = b} =
      {f | IsFirstBlockMassMaximizer f b} := by
    ext f
    constructor
    · intro h
      exact (show firstBlockMassMaximizerIndex f = b from h) ▸ isFirstBlockMassMaximizer_firstBlockMassMaximizerIndex f
    · exact fun h ↦ isFirstBlockMassMaximizer_unique (isFirstBlockMassMaximizer_firstBlockMassMaximizerIndex f) h
  change MeasurableSet {f | firstBlockMassMaximizerIndex f = b}
  rw [hSet]
  unfold IsFirstBlockMassMaximizer
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (hMax b).inter (MeasurableSet.iInter fun j ↦ ?_)
  by_cases h : b ≤ j
  · simp [h]
  · simp only [h, imp_false]
    exact (hMax j).compl

variable {n L : ℕ}

def blockProjectorDiagonal (b : Fin L) (P : BandMatrix (n + 1) L) : Fin (n + 1) → ℝ :=
  fun j ↦ (P (b, j) (b, j)).re

def normalizedBlockProjectorDirection (b : Fin L) (P : BandMatrix (n + 1) L) : Fin (n + 1) → ℂ :=
  let j := firstBlockMassMaximizerIndex (blockProjectorDiagonal b P)
  normalizedGaussianDirection (fun i ↦ P (b, i) (b, j))

theorem measurable_normalizedBlockProjectorDirection (b : Fin L) :
    Measurable (normalizedBlockProjectorDirection (n := n) b) := by
  have hD : Measurable (blockProjectorDiagonal (n := n) b) := Measurable.of_eval fun j ↦
    Complex.continuous_re.measurable.comp
      ((measurable_pi_apply (b, j)).comp (measurable_pi_apply (b, j)))
  let J := firstBlockMassMaximizerIndex ∘ blockProjectorDiagonal (n := n) b
  have hJ : Measurable J := (measurable_firstBlockMassMaximizerIndex n).comp hD
  apply measurable_normalizedGaussianDirection.comp
  exact measurable_selectedReadout (f := fun j (P : BandMatrix (n + 1) L) i ↦ P (b, i) (b, j)) hJ
    (fun j ↦ Measurable.of_eval fun i ↦ (measurable_pi_apply (b, j)).comp (measurable_pi_apply (b, i)))

theorem normalizedBlockProjectorDirection_lineProjector {v : BandVector (n + 1) L}
    (b : Fin L) (hMass : 0 < blockMass v b) :
    ∃ e : ℂ, ‖e‖ = 1 ∧
      normalizedBlockProjectorDirection b (lineProjector v) =
        e • normalizedGaussianDirection (fun j ↦ v (b, j)) := by
  let f := blockProjectorDiagonal b (lineProjector v)
  let j := firstBlockMassMaximizerIndex f
  have hMax : ∀ i, f i ≤ f j := (isFirstBlockMassMaximizer_firstBlockMassMaximizerIndex f).1
  have hD i : f i = ‖v (b, i)‖ ^ 2 := by
    change (v (b, i) * conj (v (b, i))).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have he : v (b, j) ≠ 0 := by
    intro hZero
    have hZ i : v (b, i) = 0 := by
      have hi := hMax i
      rw [hD i, hD j, hZero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hi
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v (b, i))])
    have hAll : (fun i ↦ v (b, i)) = 0 := funext hZ
    exact hMass.ne' ((directionLengthSq_eq_zero_iff _).mpr hAll)
  let c := conj (v (b, j))
  have hc : c ≠ 0 := by dsimp [c]; exact (map_ne_zero (starRingEnd ℂ)).mpr he
  have hCol : (fun i ↦ (lineProjector v) (b, i) (b, j)) = c • (fun i ↦ v (b, i)) := by
    funext i
    change v (b, i) * c = c * v (b, i)
    exact mul_comm _ _
  refine ⟨(‖c‖ : ℂ)⁻¹ * c, norm_normalizedGaussianDirection_phase hc, ?_⟩
  change normalizedGaussianDirection (fun i ↦ (lineProjector v) (b, i) (b, j)) = _
  rw [hCol, normalizedGaussianDirection_smul_ne_zero hc]

theorem unitaryRotatedCoordinateShare_unit_phase {J : Type*} [Fintype J] [DecidableEq J]
    {e : ℂ} (he : ‖e‖ = 1) (v : J → ℂ) (i : J) (U : ComplexUnitary J) :
    unitaryRotatedCoordinateShare (e • v) i U = unitaryRotatedCoordinateShare v i U := by
  unfold unitaryRotatedCoordinateShare
  rw [Matrix.mulVec_smul]
  change ‖e * (U.val *ᵥ v) i‖ ^ 2 = _
  rw [norm_mul, he, one_mul]

end NHBandPoisson
