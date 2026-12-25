module

public import NHBandPoisson.CrossoverWickFiniteDifference
public import NHBandPoisson.CrossoverAdjacentWickVariance

/-! Independent Gaussian Wick ordering identifies any two
representations of the same adjacent cubic function. -/

@[expose] public noncomputable section

open Equiv
open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

def crossoverAdjacentRawCubic (c : B→ℝ) (a : B→Fin 3→Fin 2) (u : B→Fin 3→I)
    (z : EuclideanSpace ℝ (Fin 2×I)) : ℝ :=
  ∑ b,c b*(∏ d,z (a b d,u b d))

def crossoverAdjacentFilteredCoordinates {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (i : Fin L)
    (x : Fin L×I→ℝ) : EuclideanSpace ℝ (Fin 2×I) :=
  WithLp.toLp 2 (fun p ↦ ∑ d : Fin m,w d*x ((((finRotate L).symm^(d.val+p.1.val)) i),p.2))

private theorem sum_crossoverAdjacentWickRow_apply {L : ℕ} (w : ℕ→ℝ) (m : ℕ)
    (i : Fin L) (a : Fin 2) (u : I) (x : Fin L×I→ℝ) :
    (∑ p,crossoverAdjacentWickRow w m i a u p*x p)=
      crossoverAdjacentFilteredCoordinates w m i x (a,u) := by
  simp_rw [crossoverAdjacentWickRow_eq_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let p := ((((finRotate L).symm^(d.val+a.val)) i),u)
  change (∑ q : Fin L×I,(if p=q then w d else 0)*x q)=w d*x p
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

theorem crossoverAdjacentWickLocal_eq_projection {L : ℕ} (c : B→ℝ) (a : B→Fin 3→Fin 2)
    (u : B→Fin 3→I) (w : ℕ→ℝ) (m : ℕ) (i : Fin L) :
    crossoverAdjacentWickLocal c a u w m i=
      crossoverCubicWickProjection (fun x ↦ crossoverAdjacentRawCubic c a u
        (crossoverAdjacentFilteredCoordinates w m i x)) := by
  let F (b : B) (x : Fin L×I→ℝ) := ∏ d,
    crossoverAdjacentFilteredCoordinates w m i x (a b d,u b d)
  have hF (b : B) :
      F b=fun x ↦ ∏ d,∑ p,crossoverAdjacentWickRow w m i (a b d) (u b d) p*x p := by
    funext x
    unfold F
    simp_rw [sum_crossoverAdjacentWickRow_apply]
  change _=crossoverCubicWickProjection (fun x ↦ ∑ b,c b*F b x)
  have hSum : (fun x : Fin L×I→ℝ ↦ ∑ b,c b*F b x)=∑ b,c b • F b := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hSum,map_sum]
  simp only [map_smul,hF,crossoverCubicWickProjection_filtered]
  funext x
  simp only [crossoverAdjacentWickLocal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem crossoverAdjacentWickScore_congr_raw {B' : Type*} [Fintype B'] {L : ℕ}
    (c : B→ℝ) (a : B→Fin 3→Fin 2) (u : B→Fin 3→I)
    (c' : B'→ℝ) (a' : B'→Fin 3→Fin 2) (u' : B'→Fin 3→I)
    (h : ∀ z,crossoverAdjacentRawCubic c a u z=crossoverAdjacentRawCubic c' a' u' z)
    (w : ℕ→ℝ) (m : ℕ) :
    (crossoverAdjacentWickScore c a u w m : (Fin L×I→ℝ)→ℝ)=crossoverAdjacentWickScore c' a' u' w m := by
  have hF (i : Fin L) :
      crossoverAdjacentWickLocal c a u w m i=crossoverAdjacentWickLocal c' a' u' w m i := by
    rw [crossoverAdjacentWickLocal_eq_projection,crossoverAdjacentWickLocal_eq_projection]
    exact congrArg _ (funext fun x ↦ h (crossoverAdjacentFilteredCoordinates w m i x))
  funext x
  simp only [crossoverAdjacentWickScore,hF]

end NHBandPoisson
