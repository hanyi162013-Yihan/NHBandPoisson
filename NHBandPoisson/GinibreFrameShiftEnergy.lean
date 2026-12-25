module

public import NHBandPoisson.GinibreFrameTangentGaussian

/-! The relative Gaussian energy of the constant closure shifts. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k L : ℕ}
local notation "X" => HermitianMatrixCoordinates k

theorem ginibreHermitianTangentComponent_add (x y : X) (p : GinibreHermitianComponent k) :
    ginibreHermitianTangentComponent (x+y) p =
      ginibreHermitianTangentComponent x p+ginibreHermitianTangentComponent y p := by
  have h := ginibreHermitianTangentComponent_sub (x+y) y p
  rw [add_sub_cancel_right] at h
  exact eq_add_of_sub_eq h.symm

theorem ginibrePositiveFrameQuadratic_add_constant (q : ℝ) (Y : Fin L → X) (c : X)
    (hMean : ∀ p, (∑ i, ginibreHermitianTangentComponent (Y i) p)=0) :
    ginibrePositiveFrameQuadratic q (fun i ↦ Y i+c) =
      ginibrePositiveFrameQuadratic q Y +
        (((1-q)/3)*(L:ℝ))*ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates c) := by
  simp_rw [ginibrePositiveFrameQuadratic_eq_scalar,ginibreHermitianTangentComponent_add]
  have hEnergy (p : GinibreHermitianComponent k) :=
    quadraticRingEnergy_add_constant q
      (⟨fun i ↦ ginibreHermitianTangentComponent (Y i) p,hMean p⟩ : RingIncrements L)
      (ginibreHermitianTangentComponent c p)
  simp_rw [hEnergy,Finset.sum_add_distrib,← Finset.mul_sum,ginibreHermitianFrobeniusSq_eq_component]

theorem ginibrePositiveFrameQuadratic_tangentField_add_constant {n : ℕ} (q : ℝ)
    (x : GinibreHermitianComponent k → RingIncrements (n+1)) (c : X) :
    ginibrePositiveFrameQuadratic q (fun i ↦ ginibrePositiveFrameTangentField x i+c) =
      ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x) +
        (((1-q)/3)*((n+1:ℕ):ℝ))*ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates c) := by
  apply ginibrePositiveFrameQuadratic_add_constant
  intro p
  simp only [ginibreHermitianTangentComponent_tangentField]
  exact (x p).property

end NHBandPoisson
