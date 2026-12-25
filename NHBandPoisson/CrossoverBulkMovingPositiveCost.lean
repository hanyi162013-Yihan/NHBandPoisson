module

public import NHBandPoisson.CrossoverBulkMovingPositiveSource
public import NHBandPoisson.GinibreSchurFrameQuadratic
public import NHBandPoisson.CrossoverCenterPhysicalCovariance

/-! A bounded positive frame and smoothed inverse bound the finite
source cost uniformly in the mesh and the width. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem crossoverSourcePositiveFiniteCost_le_of_frameBounds {W B C : ℝ} (hW : 0<W)
    (x : X) (T : M)
    (hF : ∀ i,‖ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i‖≤B)
    (hS : ∀ i,‖(ginibreFrameSmoothedMass (finRotate (l+1)) (ginibreFramePhysicalPrefix x) i)⁻¹‖≤C) :
    crossoverSourcePositiveFiniteCost W T x≤B*C*ginibreComplexFrobeniusSq T := by
  let F₀ := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
  let S := ginibreFrameSmoothedMass (finRotate (l+1)) (ginibreFramePhysicalPrefix x)
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let T₀ := (e:ℂ) • T
  have hB : 0≤B := (norm_nonneg _).trans (hF 0)
  have hStep (i : J) : ((T₀ᴴ*F₀ i*T₀*(S i)⁻¹).trace).re≤B*C*ginibreComplexFrobeniusSq T₀ :=
    (Complex.re_le_norm _).trans ((norm_trace_ginibreConjugatedProduct_le T₀ (F₀ i) (S i)⁻¹).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hF i) (hS i) (norm_nonneg _) hB)
        (ginibreComplexFrobeniusSq_nonneg _)))
  have he : 0≤e := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hT₀ : ginibreComplexFrobeniusSq T₀=e^2*ginibreComplexFrobeniusSq T := by
    simp only [T₀,ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_of_nonneg he,Finset.mul_sum]
  have hScale : W*(l+1:ℝ)*e^2=1 := by
    unfold e
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  unfold crossoverSourcePositiveFiniteCost ginibreRingPhysicalSchurCost ginibreSchurFrameCost ginibreSchurFramePairing
  rw [Complex.re_sum]
  change W*(∑ i : J,((T₀ᴴ*F₀ i*T₀*(S i)⁻¹).trace).re)≤_
  calc
    _ ≤ W*(∑ _ : J,B*C*ginibreComplexFrobeniusSq T₀) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hStep i) hW.le
    _ = (W*(l+1:ℝ)*e^2)*(B*C*ginibreComplexFrobeniusSq T) := by
      simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
        Finset.card_univ,hT₀]
      ring
    _ = _ := by rw [hScale,one_mul]

theorem ginibreFrameSmoothedMass_eq_ringOrdinary {H : J→M} (hL : 3≤l+1) (i : J) :
    ginibreFrameSmoothedMass (finRotate (l+1)) H i =
      ∑ j,ginibreRingOrdinaryWeight i j • ginibreFrameSiteMass H j := by
  unfold ginibreRingOrdinaryWeight
  simp_rw [ite_smul,zero_smul,sum_if_adjacent_eq_neighbors hL]
  rw [ginibreFrameSmoothedMass,Fin.sum_univ_three,smul_add,smul_add]
  simp [cycleNeighbor]

theorem crossoverSourcePositiveFiniteCost_le_of_small_steps {W K s : ℝ} (hW : 0<W)
    (x : X) (hL : 3≤l+1) (hK : 0≤K) (hs : 0≤s)
    (hTube : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K)
    (hStep : ∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s)
    (hSmall : s≤1/8) (hPert : 8*K^4*s≤1/2) (T : M) :
    crossoverSourcePositiveFiniteCost W T x≤2*K^4*ginibreComplexFrobeniusSq T := by
  have h i := crossoverCenterPhysical_ordinary_covariance_le x hL hK hs hTube hStep hSmall hPert i
  exact (crossoverSourcePositiveFiniteCost_le_of_frameBounds hW x T (fun i ↦ (h i).1)
    (fun i ↦ ginibreFrameSmoothedMass_eq_ringOrdinary hL i ▸ (h i).2.2)).trans_eq (by ring)

end NHBandPoisson
