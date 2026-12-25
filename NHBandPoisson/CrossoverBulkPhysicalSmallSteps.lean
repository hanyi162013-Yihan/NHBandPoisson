module

public import NHBandPoisson.CrossoverPhysicalBaseLimit
public import NHBandPoisson.GinibreRingClosedFrameEnergy

/-! Shrinking local physical steps give the entrywise bulk base
approximation for both scalar and microscopically shifted radial values. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 3900000 in
theorem exists_crossoverBulkPhysicalBase_entry_envelope_of_small_steps
    (l : ℕ→ℕ) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,‖a n‖≤1)
    (z : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hLocal : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let R' n (i : J[l n]) := R n i-ginibreRingRadialShift (z n) (y n) i
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R' n) (y n) (a n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    ∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ n,0≤η n ∧ ∀ i j,‖(G n-F₀ n) i j‖≤η n := by
  intro R' G F₀
  refine exists_crossoverPhysicalBase_vanishingEntryEnvelope l a hSize ha z
    (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n)) R y ?_
  intro ε hε
  have hMin : 0<min (1/8) (ε/8) := lt_min (by norm_num) (by positivity)
  filter_upwards [hz ε hε,hLocal,hs.eventually_le_const hMin] with n hz' hn hs'
  have hLoc i := ginibreRingClosedFrame_local_size (x n)
    (fun j ↦ (hn j).1.trans (hs'.trans (min_le_left _ _))) i
  have hS : s n≤ε/8 := hs'.trans (min_le_right _ _)
  refine ⟨hz',fun i ↦ ⟨?_,?_,(hn i).2.1.trans (by linarith only [hS,hε])⟩,fun i ↦ ?_⟩
  · refine (hLoc i).1.trans ?_
    have := (hn ((finRotate (l n+1)).symm i)).1.trans hS
    change 8*ginibreFrameCoordinateSize
      (ginibreFrameClosedTangentField (x n) ((finRotate (l n+1)).symm i))≤ε
    linarith only [this]
  · refine (hLoc i).2.trans ?_
    have := (hn i).1.trans hS
    linarith only [this,hε]
  · have hEq :
        ‖((y n i)⁻¹*y n (finRotate (l n+1) i)).val-1‖=
        ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖ := by
      change ‖((y n i)⁻¹).val*(y n (finRotate (l n+1) i)).val-1‖=_
      rw [show ((y n i)⁻¹).val=(y n i).valᴴ by rfl,
        ← complexUnitary_conjTranspose_mul (y n i),← Matrix.mul_sub]
      exact CStarRing.norm_coe_unitary_mul ((y n i)⁻¹)
        ((y n (finRotate (l n+1) i)).val-(y n i).val)
    exact hEq.trans_le ((hn i).2.2.trans (by linarith only [hS,hε]))

end NHBandPoisson
