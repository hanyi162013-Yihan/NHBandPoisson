module

public import NHBandPoisson.CrossoverConeSortedSpectrumGenerator

/-! The Gram chart follows an exact exponential on a diagonal axis
and an exact quadratic on a shear axis. Their accelerations and the
Weyl drift combine into the scalar radial matrix drift. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverConeGramDiagonalDirection {k : ℕ} (i : Fin k) : M[k] := Matrix.single i i 1

def crossoverConeGramShearDirection {k : ℕ} (p : FlagLowerEntry k) (d : Fin 2) : M[k] :=
  let S := Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d 1)
  S + Sᴴ

theorem crossoverConeDiagonalIncrementGram_zero_log_diagonal_axis {k : ℕ} (i : Fin k) (t : ℝ) :
    crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ) (Pi.single (Sum.inl i : K[k]) t) =
      1 + (Real.exp t - 1) • crossoverConeGramDiagonalDirection i := by
  rw [crossoverConeDiagonalIncrementGram_diagonal_axis]
  ext a b
  rw [Matrix.add_apply,Matrix.smul_apply]
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · subst a
      simp [crossoverConeGramDiagonalDirection]
    · simp [crossoverConeGramDiagonalDirection,Matrix.single,hai,Ne.symm hai,Function.update_of_ne]
  · simp [crossoverConeGramDiagonalDirection,Matrix.single,Matrix.diagonal_apply_ne _ hab,
      Matrix.one_apply_ne hab,show ¬ (i = a ∧ i = b) from fun h ↦ hab (h.1.symm.trans h.2)]

private theorem crossoverCholeskyShearAxisEntry_eq_smul (d : Fin 2) (t : ℝ) :
    crossoverCholeskyShearAxisEntry d t = t • crossoverCholeskyShearAxisEntry d 1 := by
  fin_cases d <;> simp [crossoverCholeskyShearAxisEntry,Algebra.smul_def,Complex.ofReal_div] <;> ring

private theorem normSq_crossoverCholeskyShearAxisEntry (d : Fin 2) (t : ℝ) :
    Complex.normSq (crossoverCholeskyShearAxisEntry d t) = t^2/2 := by
  fin_cases d <;>
    simp [crossoverCholeskyShearAxisEntry,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

theorem crossoverConeDiagonalIncrementGram_zero_log_shear_axis {k : ℕ}
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) :
    crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ) (Pi.single (crossoverCholeskyShearAxisLabel p d) t) =
      1 + t • crossoverConeGramShearDirection p d +
        (t^2/2 : ℝ) • crossoverConeGramDiagonalDirection p.2.val := by
  change crossoverConeDiagonalShearGram 0 p d t = _
  let S := Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d 1)
  have hS : Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d t) = t • S := by
    rw [crossoverCholeskyShearAxisEntry_eq_smul,Matrix.smul_single]
  have hD : Matrix.single p.2.val p.2.val (Complex.normSq (crossoverCholeskyShearAxisEntry d t) : ℂ) =
      (t^2/2 : ℝ) • crossoverConeGramDiagonalDirection p.2.val := by
    rw [normSq_crossoverCholeskyShearAxisEntry,crossoverConeGramDiagonalDirection,Matrix.smul_single]
    congr 1
    simp [Algebra.smul_def]
  have hC : Matrix.single p.1 p.2.val (star (crossoverCholeskyShearAxisEntry d t)) = t • Sᴴ := by
    rw [← Matrix.conjTranspose_single,hS,Matrix.conjTranspose_smul,star_trivial]
  ext i j
  rw [crossoverConeDiagonalShearGram_apply]
  simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,one_mul,mul_one]
  rw [hS,hD,hC]
  change (1 + t • S + t • Sᴴ + (t^2/2 : ℝ) • crossoverConeGramDiagonalDirection p.2.val : M[k]) i j =
    (1 + t • (S + Sᴴ) + (t^2/2 : ℝ) • crossoverConeGramDiagonalDirection p.2.val : M[k]) i j
  rw [smul_add,← add_assoc (1 : M[k])]

private theorem sum_flagLowerEntry_target {k : ℕ} (g : Fin k → ℝ) :
    (∑ p : FlagLowerEntry k, g p.2.val) = ∑ i : Fin k, (i.val : ℝ) * g i := by
  rw [Fintype.sum_sigma]
  have hRow (i : Fin k) :
      (∑ j : {j // i < j}, g j.val) = ∑ j ∈ Finset.Ioi i, g j := by
    symm
    exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_Ioi) _
  simp_rw [hRow]
  have hIoi (i : Fin k) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext j; simp
  have hIio (i : Fin k) : Finset.Iio i = Finset.univ.filter (· < i) := by ext j; simp
  simp_rw [hIoi,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter,← hIio,Finset.sum_const,nsmul_eq_mul,Fin.card_Iio]

theorem crossoverConeGramGenerator_drift_cancellation {k : ℕ} (g : Fin k → ℝ) :
    (1/2 : ℝ) * ((∑ i : Fin k, (1 + crossoverCholeskyFlowDivergence k (.inl i)) * g i) +
        2*(∑ p : FlagLowerEntry k, g p.2.val)) =
      ((k:ℝ)/2) * ∑ i, g i := by
  rw [sum_flagLowerEntry_target,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold crossoverCholeskyFlowDivergence ginibreWeylFrequencyCenter
  ring

end NHBandPoisson
