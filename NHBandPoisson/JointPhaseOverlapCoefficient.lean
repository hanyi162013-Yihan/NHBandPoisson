module

public import NHBandPoisson.JointPhaseBondTiltBounds

/-! The weighted square in Lemma 8.1 is controlled by the local
three-coordinate envelopes of the aligned phase measure. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {n : ℕ}

def pathPhaseOverlapAmplitude (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) : ℂ :=
  ∑ j, a j*g (pathPhaseVertexIndex j)

noncomputable def pathPhaseOverlap (width : ℝ) (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) : ℝ :=
  width*‖pathPhaseOverlapAmplitude a g‖^2

noncomputable def pathPhaseOverlapEnvelope (r : ℕ) (M width : ℝ)
    (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) : ℝ :=
  ∑ j, ‖a j‖^2*(width*‖g (pathPhaseVertexIndex j)‖^2*
    (1+M*(∑ l, width*‖g (pathPhaseLocalIndices j l)‖^2))^r)

theorem pathPhaseOverlapEnvelope_nonneg (r : ℕ) {M width : ℝ} (hM : 0≤M) (hW : 0≤width)
    (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) :
    0≤pathPhaseOverlapEnvelope r M width a g := by
  unfold pathPhaseOverlapEnvelope
  exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

theorem pathPhaseOverlapAmplitude_prefix (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ)
    (θ : Fin n → PhaseAngleCircle) :
    pathPhaseOverlapAmplitude a (pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g)=
      phaseCirclePrefixMultiplier (a 0*g (pathPhaseVertexIndex 0))
        (fun e ↦ a e.succ*g (pathPhaseVertexIndex e.succ)) θ := by
  rw [← sum_mul_pathPhasePrefixUnit (fun j ↦ a j*g (pathPhaseVertexIndex j)) θ]
  unfold pathPhaseOverlapAmplitude
  apply Finset.sum_congr rfl
  intro j _
  simp only [pathPhaseRotateCoordinates,pathPhaseCoordinateVertex_vertex]
  ring

theorem mul_phaseMultiplierWeightedSquare_le_overlapEnvelope (r : ℕ)
    (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ) {M width : ℝ} (hM₀ : 0≤M) (hW : 0≤width)
    (hM : ∀ i, (∑ j, ‖pathPhaseGram u t κ z i j‖)≤M) (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) :
    width*phaseMultiplierWeightedSquare r
      (fun e ↦ ‖pathPhaseBondTilt (pathPhaseGram u t κ z) width g e‖)
      (a 0*g (pathPhaseVertexIndex 0)) (fun e ↦ a e.succ*g (pathPhaseVertexIndex e.succ))≤
      pathPhaseOverlapEnvelope r M width a g := by
  let G (j : Fin (n+1)) := ∑ l, width*‖g (pathPhaseLocalIndices j l)‖^2
  have hG (j : Fin (n+1)) : 0≤G j := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hTilt (e : Fin n) : ‖pathPhaseBondTilt (pathPhaseGram u t κ z) width g e‖≤M*G e.succ := by
    simpa only [G,← Finset.mul_sum,mul_assoc] using norm_pathPhaseBondTilt_le u t κ z hW hM g e
  unfold phaseMultiplierWeightedSquare pathPhaseOverlapEnvelope
  rw [mul_add,Finset.mul_sum,Fin.sum_univ_succ]
  simp only [norm_mul,mul_pow]
  refine add_le_add ?_ (Finset.sum_le_sum (fun e _ ↦ ?_))
  · have hOne : 1≤(1+M*G 0)^r :=
      one_le_pow₀ (by linarith [mul_nonneg hM₀ (hG 0)])
    calc
      _=‖a 0‖^2*(width*‖g (pathPhaseVertexIndex 0)‖^2*1) := by ring
      _≤_ := by gcongr
  · have hP := pow_le_pow_left₀ (by positivity : 0≤1+‖pathPhaseBondTilt (pathPhaseGram u t κ z) width g e‖)
      (add_le_add le_rfl (hTilt e)) r
    calc
      _ = ‖a e.succ‖^2*(width*‖g (pathPhaseVertexIndex e.succ)‖^2*
        (1+‖pathPhaseBondTilt (pathPhaseGram u t κ z) width g e‖)^r) := by ring
      _≤_ := by gcongr

end NHBandPoisson
