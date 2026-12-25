module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates

/-! Isotropic lag covariance in the Frobenius coordinates contracts a
pair of Hermitian increments to a scalar matrix. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F × F

private theorem crossoverCompactHermitianBasis_entry_zero
    (p : P) (i j : F) (h₁ : p ≠ (i,j)) (h₂ : p ≠ (j,i)) :
    crossoverCompactHermitianBasis k p i j = 0 := by
  have h := normSq_crossoverCompactFrobeniusCoordinates_entry (Pi.single p 1) i j
  change ‖crossoverCompactHermitianBasis k p i j‖^2 = _ at h
  simp [h₁.symm, h₂.symm] at h
  exact h

theorem sum_crossoverCompactHermitianBasis_sq :
    (∑ p : P, crossoverCompactHermitianBasis k p ^ 2) = (k : ℂ) • (1 : M) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_two, Matrix.mul_apply]
  rw [Finset.sum_comm]
  by_cases h : i = j
  · subst j
    have hOne (q : P) : (∑ p : P, ((Pi.single p 1 : P → ℝ) q)^2) = 1 := by
      simp only [Pi.single_apply]
      simp [apply_ite (fun t : ℝ ↦ t^2)]
    have hPer (a : F) : (∑ p : P,
        crossoverCompactHermitianBasis k p i a * crossoverCompactHermitianBasis k p a i) = 1 := by
      have hProd (p : P) :
          crossoverCompactHermitianBasis k p i a * crossoverCompactHermitianBasis k p a i =
            (((((Pi.single p 1 : P → ℝ) (i,a))^2+
              ((Pi.single p 1 : P → ℝ) (a,i))^2) / 2 : ℝ) : ℂ) := by
        let B := crossoverCompactHermitianBasis k p
        have hB : B.IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates _
        have hAdj : B a i = star (B i a) := by
          exact ((congrFun (congrFun hB.eq a) i)).symm
        change B i a * B a i = _
        rw [hAdj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact congrArg Complex.ofReal (normSq_crossoverCompactFrobeniusCoordinates_entry _ i a)
      simp_rw [hProd]
      rw [← Complex.ofReal_sum]
      congr 1
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hOne, hOne]
      norm_num
    simp only [hPer, Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · have hPer (a : F) (p : P) :
        crossoverCompactHermitianBasis k p i a * crossoverCompactHermitianBasis k p a j = 0 := by
      by_cases hp : p = (i,a) ∨ p = (a,i)
      · have h' : p ≠ (a,j) ∧ p ≠ (j,a) := by
          constructor <;> intro hq
          · rcases hp with hp | hp
            · have hh := hp.symm.trans hq
              exact h ((congrArg Prod.fst hh).trans (congrArg Prod.snd hh))
            · exact h (congrArg Prod.snd (hp.symm.trans hq))
          · rcases hp with hp | hp
            · exact h (congrArg Prod.fst (hp.symm.trans hq))
            · have hh := hp.symm.trans hq
              exact h ((congrArg Prod.snd hh).trans (congrArg Prod.fst hh))
        rw [crossoverCompactHermitianBasis_entry_zero p a j h'.1 h'.2, mul_zero]
      · push Not at hp
        rw [crossoverCompactHermitianBasis_entry_zero p i a hp.1 hp.2, zero_mul]
    simp only [hPer, Finset.sum_const_zero, Matrix.one_apply_ne h, mul_zero]

theorem crossoverSourceFrobeniusCovariance_contraction
    (C : P → P → ℂ) (c : ℂ)
    (hC : ∀ p q, C p q = if p = q then c else 0) :
    (∑ p : P, ∑ q : P, C p q •
      (crossoverCompactHermitianBasis k p * crossoverCompactHermitianBasis k q)) =
        (c * (k : ℂ)) • (1 : M) := by
  have hSum (p : P) : (∑ q : P, C p q •
      (crossoverCompactHermitianBasis k p * crossoverCompactHermitianBasis k q)) =
        c • crossoverCompactHermitianBasis k p ^ 2 := by
    classical
    simp_rw [hC]
    simp [ite_smul, pow_two]
  simp_rw [hSum]
  rw [← Finset.smul_sum, sum_crossoverCompactHermitianBasis_sq, smul_smul]

end NHBandPoisson
