module

public import NHBandPoisson.CrossoverHierarchicalFrameCoupling
public import NHBandPoisson.CrossoverUnrestrictedComponentSplit
public import NHBandPoisson.CrossoverUnrestrictedShearComponents

/-! Reading the row assembly in Frobenius-orthonormal coordinates
exhibits the old coordinates, new diagonal, and rescaled shear drives. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates k
local notation "E[" L "]" => EuclideanSpace ℝ (Fin L)
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

def crossoverFrameGaussianComponents {k L : ℕ} (x : F[k,L]) (p : K[k]) : E[L] :=
  WithLp.toLp 2 (fun i ↦ ginibreHermitianTangentComponent (x i) p)

theorem measurable_crossoverFrameGaussianComponents (k L : ℕ) :
    Measurable (crossoverFrameGaussianComponents (k := k) (L := L)) := by
  apply Measurable.of_eval
  intro p
  change Measurable (fun x : F[k,L] ↦ WithLp.toLp 2 (fun i ↦ ginibreHermitianTangentComponent (x i) p))
  have hm : Measurable (fun x : F[k,L] ↦ fun i ↦ ginibreHermitianTangentComponent (x i) p) :=
    Measurable.of_eval fun i ↦
      ((ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable).comp
        (measurable_pi_apply i)
  exact (PiLp.continuous_toLp 2 _).measurable.comp hm

theorem crossoverFrameGaussianComponents_unrestricted_assemble {k n : ℕ}
    (x : F[k,n+1]) (v : E[n+1]) (z : Z[k,n]) (p : K[k+1]) :
    crossoverFrameGaussianComponents (ginibreFrameRankAssemble x v.ofLp (crossoverUnrestrictedShear z)) p =
      Sum.elim (crossoverFrameGaussianComponents x)
        (Sum.elim (fun _ : Fin 1 ↦ v) (fun b ↦ Real.sqrt 2 • crossoverUnrestrictedShearComponents z b))
        (crossoverFrameComponentSplit k p) := by
  let y := ginibreFrameRankAssemble x v.ofLp (crossoverUnrestrictedShear z)
  have h (i : Fin (n + 1)) : ((y i).1 (Fin.last k),
      ((fun j ↦ (y i).2 (hermitianLastUpperEntry j)),
        ((fun j ↦ (y i).1 j.castSucc), (fun b ↦ (y i).2 (hermitianLeadingUpperEntry b))))) =
      (v i, (crossoverUnrestrictedShear z i, x i)) := by
    rw [← hermitianLastCoordinateSplitEquiv_apply]
    unfold y ginibreFrameRankAssemble
    rw [MeasurableEquiv.apply_symm_apply]
  have hD (i : Fin (n + 1)) : (y i).1 (Fin.last k) = v i := congrArg Prod.fst (h i)
  have hU (i : Fin (n + 1)) (j : Fin k) :
      (y i).2 (hermitianLastUpperEntry j) = crossoverUnrestrictedShear z i j :=
    congrArg (fun a : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ a.2.1 j) (h i)
  have hLeadD (i : Fin (n + 1)) (j : Fin k) : (y i).1 j.castSucc = (x i).1 j :=
    congrArg (fun a : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ a.2.2.1 j) (h i)
  have hLeadU (i : Fin (n + 1)) (b : FlagLowerEntry k) :
      (y i).2 (hermitianLeadingUpperEntry b) = (x i).2 b :=
    congrArg (fun a : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ a.2.2.2 b) (h i)
  rcases p with p | (p | p)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) p
    · rw [crossoverFrameComponentSplit_last_diag]
      ext i
      exact hD i
    · rw [crossoverFrameComponentSplit_diag]
      ext i
      exact hLeadD i j
  · obtain ⟨p, rfl⟩ := (hermitianLastUpperEntrySplit k).surjective p
    rcases p with j | b
    · change crossoverFrameGaussianComponents y (.inr (.inl (hermitianLastUpperEntry j))) = _
      rw [show hermitianLastUpperEntrySplit k (.inl j) = hermitianLastUpperEntry j from rfl,
        crossoverFrameComponentSplit_last_re]
      ext i
      change Real.sqrt 2 * ((y i).2 (hermitianLastUpperEntry j)).re =
        Real.sqrt 2 * crossoverUnrestrictedShearComponents z (j, 0) i
      rw [hU]
      rfl
    · rw [show hermitianLastUpperEntrySplit k (.inr b) = hermitianLeadingUpperEntry b from rfl,
        crossoverFrameComponentSplit_leading_re]
      ext i
      change Real.sqrt 2 * ((y i).2 (hermitianLeadingUpperEntry b)).re =
        Real.sqrt 2 * ((x i).2 b).re
      rw [hLeadU]
  · obtain ⟨p, rfl⟩ := (hermitianLastUpperEntrySplit k).surjective p
    rcases p with j | b
    · rw [show hermitianLastUpperEntrySplit k (.inl j) = hermitianLastUpperEntry j from rfl,
        crossoverFrameComponentSplit_last_im]
      ext i
      change Real.sqrt 2 * ((y i).2 (hermitianLastUpperEntry j)).im =
        Real.sqrt 2 * crossoverUnrestrictedShearComponents z (j, 1) i
      rw [hU]
      rfl
    · rw [show hermitianLastUpperEntrySplit k (.inr b) = hermitianLeadingUpperEntry b from rfl,
        crossoverFrameComponentSplit_leading_im]
      ext i
      change Real.sqrt 2 * ((y i).2 (hermitianLeadingUpperEntry b)).im =
        Real.sqrt 2 * ((x i).2 b).im
      rw [hLeadU]

end NHBandPoisson
