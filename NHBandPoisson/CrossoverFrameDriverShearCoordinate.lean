module

public import NHBandPoisson.CrossoverOutsideShearCoordinateMoments
public import NHBandPoisson.CrossoverCoupledShearCorrectionMeasurable

/-! Read a shear column from its rank driver inside any larger
recursive frame, with no change from the later rank steps. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "F[" k "," n "]" => Fin n → X[k]
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverFrameDriverShearEntry (k : ℕ) (b : Fin k) : (m : ℕ) → FlagLowerEntry (k + 1 + m)
  | 0 => hermitianLastUpperEntry b
  | m + 1 => hermitianLeadingUpperEntry (crossoverFrameDriverShearEntry k b m)

theorem crossoverFrameDriverShearEntry_indices (k : ℕ) (b : Fin k) :
    ∀ m, (crossoverFrameDriverShearEntry k b m).1.val = b.val ∧
      (crossoverFrameDriverShearEntry k b m).2.val.val = k
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => crossoverFrameDriverShearEntry_indices k b m

theorem exists_crossoverFrameDriverShearEntry_of_row {k m : ℕ}
    (p : FlagLowerEntry (k + 1 + m)) (hp : p.2.val.val = k) :
    ∃ b : Fin k, crossoverFrameDriverShearEntry k b m = p := by
  have hlt : p.1.val < k := by
    have h : p.1.val < p.2.val.val := p.2.property
    rwa [hp] at h
  let b : Fin k := ⟨p.1.val, hlt⟩
  obtain ⟨h₁, h₂⟩ := crossoverFrameDriverShearEntry_indices k b m
  refine ⟨b, ?_⟩
  let z := crossoverFrameDriverShearEntry k b m
  have hi : z.1 = p.1 := Fin.ext h₁
  have hj : z.2.val = p.2.val := Fin.ext (h₂.trans hp.symm)
  change z = p
  rcases z with ⟨u, v⟩
  rcases p with ⟨u', v'⟩
  change u = u' at hi
  subst u'
  exact congrArg (fun a : {j : Fin (k + 1 + m) // u < j} ↦ (⟨u, a⟩ : FlagLowerEntry (k + 1 + m)))
    (Subtype.ext hj)

private theorem crossoverClosedLeadingShear_coupledStep {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (x : U[r,n])
    (z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (((Fin n × Fin r) ⊕ Fin r) × Fin 2))
    (i : Fin (n + 1)) (a : FlagLowerEntry r) :
    let y := crossoverHierarchicalFrameCoupledStep K (x, z)
    (ginibreFrameCloseCoordinates y.1 i).2 (hermitianLeadingUpperEntry a) =
      (ginibreFrameCloseCoordinates x.1 i).2 a ∧
        (y.2 i).2 (hermitianLeadingUpperEntry a) = (x.2 i).2 a := by
  intro y
  let A := crossoverCoupledFreeDiagonal z.1
  let B := ginibreFrameCoupledFreeRow K ((A, x.1), z.2)
  have h₁ := hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble x.1 A B i
  have h₂ : hermitianLastCoordinateSplitEquiv r (y.2 i) =
      (z.1 i, (crossoverUnrestrictedShear z.2 i, x.2 i)) := by
    change hermitianLastCoordinateSplitEquiv r ((hermitianLastCoordinateSplitEquiv r).symm _) = _
    rw [MeasurableEquiv.apply_symm_apply]
  let E := fun p : ℝ × ((Fin r → ℂ) × X[r]) ↦ p.2.2.2 a
  have hC := congrArg E h₁
  have hU := congrArg E h₂
  unfold E at hC hU
  rw [hermitianLastCoordinateSplitEquiv_apply] at hC hU
  exact ⟨hC, hU⟩

set_option maxHeartbeats 5000000 in
theorem crossoverFrameDriverShearEntry_readout_prefix {n : ℕ} (k : ℕ)
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) (b : Fin k) :
    ∀ (m : ℕ) (p : P[n,k+1+m]),
      let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p
      let p₀ := crossoverHierarchicalFrameDriverPrefix n (k + 1) m p
      let y := crossoverHierarchicalFrameDriverReadout K (k + 1) p₀
      (ginibreFrameCloseCoordinates x.1 i).2 (crossoverFrameDriverShearEntry k b m) =
        (ginibreFrameCloseCoordinates y.1 i).2 (hermitianLastUpperEntry b) ∧
      (x.2 i).2 (crossoverFrameDriverShearEntry k b m) = (y.2 i).2 (hermitianLastUpperEntry b) := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨rfl, rfl⟩
  | succ m ih =>
    intro p
    let x := crossoverHierarchicalFrameDriverReadout K (k + 1 + m) p.1
    let a := crossoverFrameDriverShearEntry k b m
    obtain ⟨hC, hU⟩ := crossoverClosedLeadingShear_coupledStep K x p.2 i a
    exact ⟨hC.trans (ih p.1).1, hU.trans (ih p.1).2⟩

end NHBandPoisson
