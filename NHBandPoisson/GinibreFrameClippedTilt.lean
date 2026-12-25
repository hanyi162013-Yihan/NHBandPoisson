module

public import NHBandPoisson.GinibreAffineCyclicClippedTilt
public import NHBandPoisson.GinibreFramePairComponents

/-! The clipped two-increment positive-frame action has a uniform Gaussian moment in the bulk. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "K" => GinibreHermitianComponent (k+1)

theorem ginibreFrameCoordinateRemainder_eq_affine (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2 × K)) :
    ginibreFrameCoordinateRemainder q x =
      (1-q)*ginibreFrameCoordinateRemainder 0 x+q*ginibreFrameCoordinateRemainder 1 x := by
  simp only [ginibreFrameCoordinateRemainder,ginibreFramePairRemainder,ginibreFramePairTangentModel,
    ginibreFramePairAction,ginibrePositiveLocalAction]
  ring

theorem exists_ginibreFrameClippedTilt_bounds (B : ℝ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] {v : ℝ≥0} {S : Matrix (J × K) (J × K) ℝ},
        0<v → S.PosSemidef → ((v:ℝ) • (1:Matrix (J × K) (J × K) ℝ)-S).PosSemidef →
        ∀ (e : Equiv.Perm J), (∀ i, e.symm i≠i) → ∀ {T : ℝ}, 0<T → T≤δ →
        ∀ {q : ℝ}, 0≤q → q≤1 → ∀ t : ℝ, (v:ℝ)*|t|≤B →
        let μ := multivariateGaussian (0:EuclideanSpace ℝ (J × K)) S
        let F := ginibreAdjacentSum e (ginibreFrameCoordinateRemainder q ∘ ginibreEuclideanClip T)
        let a := C*|t| *(v:ℝ)^2*Fintype.card J
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          Real.exp (-a) ≤ (∫ x, Real.exp (t*F x) ∂μ) ∧
          (∫ x, Real.exp (t*F x) ∂μ) ≤ Real.exp a := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    (ginibreFrameCoordinateRemainder (k:=k)) ginibreFrameCoordinateRemainder_eq_affine
    (contDiffAt_ginibreFrameCoordinateRemainder 0) (contDiffAt_ginibreFrameCoordinateRemainder 1)
    (isBigO_ginibreFrameCoordinateRemainder (by norm_num) (by norm_num))
    (isBigO_ginibreFrameCoordinateRemainder (by norm_num) (by norm_num)) B
  refine ⟨δ,C,hδ,hC,?_⟩
  intro J _ _ v S hv hS hCov e he T hT hCut q hq hq' t ht
  exact H hv hS hCov Finset.univ e he hT hCut hq hq' t ht

end NHBandPoisson
