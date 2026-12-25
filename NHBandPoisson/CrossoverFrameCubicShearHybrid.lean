module

public import NHBandPoisson.CrossoverFrameCubicRowClassification

/-! Mixing the conditioned low rows with the free high rows lets one
replace the shear projections in decreasing order of rank. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "C" => GinibreHermitianComponent k

def crossoverFrameCubicShearHybrid (cutoff : ℕ) (x y : X) : X :=
  (x.1, fun p ↦ if p.2.val.val < cutoff then x.2 p else y.2 p)

@[simp] theorem crossoverFrameCubicShearHybrid_full (x y : X) :
    crossoverFrameCubicShearHybrid k x y = x := by
  refine Prod.ext rfl ?_
  funext p
  change (if p.2.val.val < k then x.2 p else y.2 p) = x.2 p
  exact ite_eq_left p.2.val.isLt

@[simp] theorem crossoverFrameCubicShearHybrid_zero (x y : X) :
    crossoverFrameCubicShearHybrid 0 x y = (x.1, y.2) := by
  refine Prod.ext rfl ?_
  funext p
  change (if p.2.val.val < 0 then x.2 p else y.2 p) = y.2 p
  exact ite_eq_right (Nat.not_lt_zero _)

theorem crossoverFrameComplexComponent_shearHybrid (cutoff : ℕ) (x y : X) (a : C) :
    crossoverFrameComplexComponent (crossoverFrameCubicShearHybrid cutoff x y) a =
      match crossoverFrameComplexComponentShearRow a with
      | none => crossoverFrameComplexComponent x a
      | some i => if i.val < cutoff then crossoverFrameComplexComponent x a
          else crossoverFrameComplexComponent y a := by
  rcases a with i | (p | p)
  · rfl
  · rfl
  · by_cases h : p.2.val.val < cutoff <;>
      simp [crossoverFrameComplexComponentShearRow, crossoverFrameComplexComponentShear,
        crossoverFrameComplexComponent, crossoverFrameCubicShearHybrid, h]

theorem crossoverFrameComplexComponent_shearHybrid_succ (j : Fin k) (x y : X) (a : C) :
    crossoverFrameComplexComponent (crossoverFrameCubicShearHybrid (j.val + 1) x y) a =
      if crossoverFrameComplexComponentShearRow a = some j then crossoverFrameComplexComponent x a
      else crossoverFrameComplexComponent (crossoverFrameCubicShearHybrid j.val x y) a := by
  simp only [crossoverFrameComplexComponent_shearHybrid]
  cases h : crossoverFrameComplexComponentShearRow a with
  | none => rfl
  | some i =>
    simp only [Option.some.injEq]
    by_cases hEq : i = j
    · subst i
      simp
    · have hNe : i.val ≠ j.val := fun h' ↦ hEq (Fin.ext h')
      have hLt : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp [hEq, hLt]

theorem crossoverFrameCubicBalanced_shearHybrid_two_factors {k : ℕ}
    (r : Fin 3 → Fin 2 × GinibreHermitianComponent (k + 1)) (h : crossoverFrameCubicBalanced r)
    (j : Fin (k + 1)) (x y : HermitianMatrixCoordinates (k + 1) × HermitianMatrixCoordinates (k + 1))
    (h₀ : crossoverFrameComplexComponentShearRow (r 0).2 = some j)
    (h₁ : crossoverFrameComplexComponentShearRow (r 1).2 = some j) :
    let c (d : Fin 3) := crossoverFrameComplexComponent (crossoverAdjacentFrameInput x (r d).1) (r d).2
    let h (d : Fin 3) := crossoverFrameComplexComponent
      (crossoverFrameCubicShearHybrid j.val (crossoverAdjacentFrameInput x (r d).1)
        (crossoverAdjacentFrameInput y (r d).1)) (r d).2
    let h' (d : Fin 3) := crossoverFrameComplexComponent
      (crossoverFrameCubicShearHybrid (j.val + 1) (crossoverAdjacentFrameInput x (r d).1)
        (crossoverAdjacentFrameInput y (r d).1)) (r d).2
    (∏ d, h' d) - (∏ d, h d) =
      ((c 0 - h 0) * h 1 + (c 1 - h 1) * h 0 + (c 0 - h 0) * (c 1 - h 1)) * h 2 := by
  intro c l l'
  have h₂ := crossoverFrameCubicBalanced_third_outside_shearRow r h j h₀ h₁
  have e₀ : l' 0 = c 0 := by
    simp [l', c, crossoverFrameComplexComponent_shearHybrid_succ, h₀]
  have e₁ : l' 1 = c 1 := by
    simp [l', c, crossoverFrameComplexComponent_shearHybrid_succ, h₁]
  have e₂ : l' 2 = l 2 := by unfold l' l; rw [crossoverFrameComplexComponent_shearHybrid_succ, ite_eq_right h₂]
  rw [Fin.prod_univ_three, Fin.prod_univ_three, e₀, e₁, e₂]
  ring

theorem crossoverFrameCubic_shearHybrid_one_factor {k : ℕ}
    (r : Fin 3 → Fin 2 × GinibreHermitianComponent (k + 1))
    (j : Fin (k + 1)) (x y : HermitianMatrixCoordinates (k + 1) × HermitianMatrixCoordinates (k + 1))
    (h₀ : crossoverFrameComplexComponentShearRow (r 0).2 = some j)
    (h₁ : crossoverFrameComplexComponentShearRow (r 1).2 ≠ some j)
    (h₂ : crossoverFrameComplexComponentShearRow (r 2).2 ≠ some j) :
    let c (d : Fin 3) := crossoverFrameComplexComponent (crossoverAdjacentFrameInput x (r d).1) (r d).2
    let h (d : Fin 3) := crossoverFrameComplexComponent
      (crossoverFrameCubicShearHybrid j.val (crossoverAdjacentFrameInput x (r d).1)
        (crossoverAdjacentFrameInput y (r d).1)) (r d).2
    let h' (d : Fin 3) := crossoverFrameComplexComponent
      (crossoverFrameCubicShearHybrid (j.val + 1) (crossoverAdjacentFrameInput x (r d).1)
        (crossoverAdjacentFrameInput y (r d).1)) (r d).2
    (∏ d, h' d) - (∏ d, h d) = (c 0 - h 0) * h 1 * h 2 := by
  intro c l l'
  have e₀ : l' 0 = c 0 := by
    simp [l', c, crossoverFrameComplexComponent_shearHybrid_succ, h₀]
  have e₁ : l' 1 = l 1 := by unfold l' l; rw [crossoverFrameComplexComponent_shearHybrid_succ, ite_eq_right h₁]
  have e₂ : l' 2 = l 2 := by unfold l' l; rw [crossoverFrameComplexComponent_shearHybrid_succ, ite_eq_right h₂]
  rw [Fin.prod_univ_three, Fin.prod_univ_three, e₀, e₁, e₂]
  ring

end NHBandPoisson
