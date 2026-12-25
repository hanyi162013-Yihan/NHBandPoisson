module

public import NHBandPoisson.CrossoverConeMatrixGenerator
public import NHBandPoisson.CrossoverCompactFrobeniusConjugation
public import NHBandPoisson.GinibreHermitianRealVolume
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! The Gram chart directions are the same orthonormal Hermitian
basis used to prove invariance of the compact Gaussian law. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem flagLowerEntry_eq_iff {k : ℕ} (p q : FlagLowerEntry k) :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases p with ⟨i,⟨j,h⟩⟩
    rcases q with ⟨a,⟨b,h'⟩⟩
    intro H
    change i = a ∧ j = b at H
    obtain ⟨rfl,rfl⟩ := H
    rfl

theorem isHermitian_crossoverConeGramAxisDirection {k : ℕ} (d : K[k]) :
    (crossoverConeGramAxisDirection d).IsHermitian := by
  rcases d with i | (p | p)
  · change (Matrix.single i i (1:ℂ))ᴴ = _
    rw [Matrix.conjTranspose_single,star_one]
    rfl
  all_goals
    unfold crossoverConeGramAxisDirection crossoverConeGramShearDirection
    change (_ + _)ᴴ = _
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]

theorem crossoverConeGramAxisDirection_eq_compactBasis {k : ℕ} (d : K[k]) :
    crossoverConeGramAxisDirection d =
      crossoverCompactHermitianBasis k (ginibreHermitianRealIndex k d) := by
  let e := ginibreHermitianRealIndex k
  let y (p : Fin k × Fin k) := crossoverCompactFrobeniusWeight p * (Pi.single (e d) 1 : Fin k × Fin k → ℝ) p
  have hy (q : K[k]) : y (e q) = crossoverCompactFrobeniusWeight (e q) * (Pi.single d 1 : K[k] → ℝ) q := by
    unfold y
    simp only [Pi.single_apply,e.injective.eq_iff]
  unfold crossoverCompactHermitianBasis
  rw [crossoverCompactFrobeniusCoordinates_apply,ginibreHermitianRealCoordinates_eq_realVolumeEquiv,
    ← hermitianMatrixOfCoordinates_readout _ (isHermitian_crossoverConeGramAxisDirection d)]
  congr 1
  rw [ginibreHermitianRealVolumeEquiv_apply]
  apply Prod.ext
  · funext i
    change (crossoverConeGramAxisDirection d i i).re = y (e (.inl i))
    rw [hy]
    change _ = crossoverCompactFrobeniusWeight (i,i) * (Pi.single d 1 : K[k] → ℝ) (.inl i)
    rcases d with j | (p | p)
    · by_cases h : j = i
      · subst j
        simp [crossoverConeGramAxisDirection,crossoverConeGramDiagonalDirection,crossoverCompactFrobeniusWeight]
      · simp [crossoverConeGramAxisDirection,crossoverConeGramDiagonalDirection,crossoverCompactFrobeniusWeight,
          Matrix.single,h,Ne.symm h]
    all_goals
      have h₁ : ¬ (p.2.val = i ∧ p.1 = i) := fun h ↦ p.2.property.ne (h.2.trans h.1.symm)
      simp [crossoverConeGramAxisDirection,crossoverConeGramShearDirection,crossoverCompactFrobeniusWeight,
        Matrix.single,h₁]
  · funext q
    change crossoverConeGramAxisDirection d q.1 q.2.val =
      (y (e (.inr (.inl q))) : ℂ) + Complex.I * (y (e (.inr (.inr q))) : ℂ)
    rw [hy,hy]
    change _ =
      ((crossoverCompactFrobeniusWeight (q.1,q.2.val) * (Pi.single d 1 : K[k] → ℝ) (.inr (.inl q)) : ℝ) : ℂ) +
        Complex.I * ((crossoverCompactFrobeniusWeight (q.2.val,q.1) * (Pi.single d 1 : K[k] → ℝ) (.inr (.inr q)) : ℝ) : ℂ)
    rcases d with i | (p | p)
    · have h : ¬ (i = q.1 ∧ i = q.2.val) := fun h ↦ q.2.property.ne (h.1.symm.trans h.2)
      simp [crossoverConeGramAxisDirection,crossoverConeGramDiagonalDirection,Matrix.single,h]
    · have hWrong : ¬ (p.2.val = q.1 ∧ p.1 = q.2.val) := by
        rintro ⟨h₁,h₂⟩
        exact lt_asymm p.2.property (calc
          p.2.val = q.1 := h₁
          _ < q.2.val := q.2.property
          _ = p.1 := h₂.symm)
      by_cases h : p = q
      · subst q
        simp [crossoverConeGramAxisDirection,crossoverConeGramShearDirection,crossoverCompactFrobeniusWeight,
          crossoverCholeskyShearAxisEntry,Matrix.single,p.2.property.ne,one_div]
      · have hRight : ¬ (p.2.val = q.2.val ∧ p.1 = q.1) := fun h' ↦ h ((flagLowerEntry_eq_iff p q).mpr h'.symm)
        simp [crossoverConeGramAxisDirection,crossoverConeGramShearDirection,crossoverCompactFrobeniusWeight,
          Matrix.single,hWrong,hRight,Ne.symm h]
    · have hWrong : ¬ (p.2.val = q.1 ∧ p.1 = q.2.val) := by
        rintro ⟨h₁,h₂⟩
        exact lt_asymm p.2.property (calc
          p.2.val = q.1 := h₁
          _ < q.2.val := q.2.property
          _ = p.1 := h₂.symm)
      by_cases h : p = q
      · subst q
        simp [crossoverConeGramAxisDirection,crossoverConeGramShearDirection,crossoverCompactFrobeniusWeight,
          crossoverCholeskyShearAxisEntry,Matrix.single,p.2.property.ne',one_div]
      · have hRight : ¬ (p.2.val = q.2.val ∧ p.1 = q.1) := fun h' ↦ h ((flagLowerEntry_eq_iff p q).mpr h'.symm)
        simp [crossoverConeGramAxisDirection,crossoverConeGramShearDirection,crossoverCompactFrobeniusWeight,
          Matrix.single,hWrong,hRight,Ne.symm h]

end NHBandPoisson
