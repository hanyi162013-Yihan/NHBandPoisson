module

public import NHBandPoisson.CrossoverFrameDriverShearReadout

/-! The actual complex monomial factors read out a current correction,
a current free coordinate, or a coordinate independent of that driver. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

def crossoverFrameShearOrientation {r : ℕ} (a : GinibreHermitianComponent r) (z : ℂ) : ℂ :=
  match a with
  | .inr (.inr _) => conj z
  | _ => z

def crossoverFrameShearOrientationSign {r : ℕ} (a : GinibreHermitianComponent r) (d : Fin 2) : ℝ :=
  match a with
  | .inr (.inr _) => if d = 0 then 1 else -1
  | _ => 1

theorem abs_crossoverFrameShearOrientationSign {r : ℕ} (a : GinibreHermitianComponent r) (d : Fin 2) :
    |crossoverFrameShearOrientationSign a d| = 1 := by
  rcases a with i | (p | p)
  · simp [crossoverFrameShearOrientationSign]
  · simp [crossoverFrameShearOrientationSign]
  · change |(if d = 0 then (1 : ℝ) else -1)| = 1
    by_cases h : d = 0 <;> simp [h]

theorem crossoverComplexRealPart_orientation {r : ℕ} (a : GinibreHermitianComponent r) (d : Fin 2) (z : ℂ) :
    crossoverComplexRealPart d (crossoverFrameShearOrientation a z) =
      crossoverFrameShearOrientationSign a d * crossoverComplexRealPart d z := by
  rcases a with i | (p | p)
  · simp [crossoverFrameShearOrientation, crossoverFrameShearOrientationSign]
  · simp [crossoverFrameShearOrientation, crossoverFrameShearOrientationSign]
  · by_cases h : d = 0 <;>
      simp [crossoverComplexRealPart, crossoverFrameShearOrientation, crossoverFrameShearOrientationSign, h]

theorem crossoverComplexRealPart_sub (d : Fin 2) (x y : ℂ) :
    crossoverComplexRealPart d (x - y) = crossoverComplexRealPart d x - crossoverComplexRealPart d y := by
  by_cases h : d = 0 <;> simp [crossoverComplexRealPart, h, Complex.sub_re, Complex.sub_im]

theorem crossoverComplexRealPart_real_mul (d : Fin 2) (s : ℝ) (z : ℂ) :
    crossoverComplexRealPart d ((s : ℂ) * z) = s * crossoverComplexRealPart d z := by
  by_cases h : d = 0 <;> simp [crossoverComplexRealPart, h, Complex.mul_re, Complex.mul_im]

theorem crossoverFrameComplexComponent_eq_oriented_shear {r : ℕ}
    (x : X[r]) (a : GinibreHermitianComponent r) (p : FlagLowerEntry r)
    (h : crossoverFrameComplexComponentShear a = some p) :
    crossoverFrameComplexComponent x a = crossoverFrameShearOrientation a (x.2 p) := by
  rcases a with i | (t | t)
  · simp [crossoverFrameComplexComponentShear] at h
  · have ht : t = p := Option.some.inj h
    subst p
    rfl
  · have ht : t = p := Option.some.inj h
    subst p
    rfl

def crossoverFrameDriverShearHybrid {n r : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (cutoff : ℕ) (p : P[n,r]) (i : Fin (n + 1)) : X[r] :=
  let x := crossoverHierarchicalFrameDriverReadout K r p
  crossoverFrameCubicShearHybrid cutoff (ginibreFrameCloseCoordinates x.1 i) (x.2 i)

theorem crossoverFrameDriverShearHybrid_current_components {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : P[n,k+1+m]) (i : Fin (n + 1)) (b : Fin k) (a : GinibreHermitianComponent (k + 1 + m))
    (ha : crossoverFrameComplexComponentShear a = some (crossoverFrameDriverShearEntry k b m)) :
    let S := crossoverFrameCurrentShearSplit n k m
    let y := crossoverFrameOtherFrozenDriverReadout K (S p).1
    let z := (S p).2
    let w := ginibreFrameCoupledFreeRow K ((y.2, y.1), z)
    crossoverFrameComplexComponent (crossoverFrameDriverShearHybrid K k p i) a =
      crossoverFrameShearOrientation a (crossoverUnrestrictedShear z i b) ∧
    crossoverFrameComplexComponent (crossoverFrameDriverShearHybrid K (k + 1) p i) a =
      crossoverFrameShearOrientation a (ginibreFrameClosedShearRow y.2 y.1 w (i, b)) := by
  intro S y z w
  let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p
  let e := crossoverFrameDriverShearEntry k b m
  have hr : e.2.val.val = k := (crossoverFrameDriverShearEntry_indices k b m).2
  have hP : S.symm ((S p).1, (S p).2) = p := by rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  have h := crossoverFrameDriverShearEntry_readout_currentSplit K (S p).1 (S p).2 i b
  change (ginibreFrameCloseCoordinates
      (crossoverHierarchicalFrameDriverReadout K (k + 1 + m) (S.symm ((S p).1, (S p).2))).1 i).2 e =
      ginibreFrameClosedShearRow y.2 y.1 w (i, b) ∧
    ((crossoverHierarchicalFrameDriverReadout K (k + 1 + m) (S.symm ((S p).1, (S p).2))).2 i).2 e =
      crossoverUnrestrictedShear z i b at h
  rw [hP] at h
  constructor
  · rw [crossoverFrameComplexComponent_eq_oriented_shear _ a e ha]
    change crossoverFrameShearOrientation a (if e.2.val.val < k then
      (ginibreFrameCloseCoordinates x.1 i).2 e else (x.2 i).2 e) = _
    rw [hr, ite_eq_right (Nat.lt_irrefl k), h.2]
  · rw [crossoverFrameComplexComponent_eq_oriented_shear _ a e ha]
    change crossoverFrameShearOrientation a (if e.2.val.val < k + 1 then
      (ginibreFrameCloseCoordinates x.1 i).2 e else (x.2 i).2 e) = _
    rw [hr, ite_eq_left (Nat.lt_succ_self k), h.1]

theorem crossoverFrameDriverShearHybrid_outside_realPart {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (p : P[n,k+1+m]) (i : Fin (n + 1)) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2)
    (ha : crossoverFrameComplexComponentShearRow a ≠ some (⟨k, by omega⟩ : Fin (k + 1 + m))) :
    s * crossoverComplexRealPart d (crossoverFrameComplexComponent (crossoverFrameDriverShearHybrid K k p i) a) =
      crossoverOutsideShearCoordinate K s i a d ((crossoverFrameCurrentShearSplit n k m) p).1 := by
  let S := crossoverFrameCurrentShearSplit n k m
  let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p
  let row : Fin (k + 1 + m) := ⟨k, by omega⟩
  have hx := crossoverFrameComplexComponent_outsideShearRow row (ginibreFrameCloseCoordinates x.1 i) (x.2 i) a ha
  have hRead := crossoverFrameCubicOutsideDriverReadout_split_eq k K m (S p).1 (S p).2 0 i
  have hP : S.symm ((S p).1, (S p).2) = p := by rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  change crossoverFrameCubicOutsideDriverReadout K (S.symm ((S p).1, (S p).2)) i =
    crossoverFrameCubicOutsideDriverReadout K (S.symm ((S p).1, 0)) i at hRead
  rw [hP] at hRead
  have hEq := congrArg (fun y : X[k+1+m] ↦ crossoverFrameComplexComponent y a) hRead
  change crossoverFrameComplexComponent (crossoverFrameCubicOutsideShearRow k
    (ginibreFrameCloseCoordinates x.1 i) (x.2 i)) a = _ at hEq
  have hf := hx.symm.trans hEq
  exact congrArg (fun z : ℂ ↦ s * crossoverComplexRealPart d z) hf

end NHBandPoisson
