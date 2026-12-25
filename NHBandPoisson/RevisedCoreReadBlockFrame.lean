module

public import NHBandPoisson.RevisedCoreReadBlock

/-! Section 6.2. The central block is a contraction of the isometric
three-block frame. Its squared Hilbert–Schmidt norm controls the sum of
the spectral weights in the directional energy tilt. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {W n m : ℕ}

theorem revisedCore_block_contraction (H : Matrix (Site W n) (Fin (m+1)) ℂ) (a : Fin n)
    (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1) (v : Fin (m+1) → ℂ) :
    directionTotal (revisedCoreReadBlock H a *ᵥ v) ≤ directionTotal v := by
  let e : Fin W ↪ RevisedCoreIndex W a :=
    ⟨directionCenter a,fun _ _ h ↦ congrArg (fun u : RevisedCoreIndex W a ↦ u.val.2) h⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun j : RevisedCoreIndex W a ↦ ‖(revisedCoreRead H a *ᵥ v) j‖^2)
    (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_map] at h
  exact h.trans_eq (directionTotal_frame _ hv v)

theorem revisedCore_block_energy (H : Matrix (Site W n) (Fin (m+1)) ℂ) (a : Fin n)
    (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1)
    (w : ℂ) (v : Fin (m+1) → ℂ) :
    directionEnergy w (WithLp.toLp 2 (revisedCoreRead H a *ᵥ v)) =
      3*‖w‖^2 * directionTotal (revisedCoreReadBlock H a *ᵥ v) / directionTotal v := by
  rw [directionEnergy,EuclideanSpace.norm_sq_eq,← directionTotal_frame _ hv v]
  rfl

theorem revisedCore_block_spectrum_sum_sharp (H : Matrix (Site W n) (Fin (m+1)) ℂ)
    (a : Fin n) (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1)
    {w : ℂ} (b : Fin (m+1) → ℝ)
    (h : ∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (revisedCoreRead H a *ᵥ v))) :
    ∑ j, b j ≤ 3*‖w‖^2 * matrixSquareMass (revisedCoreReadBlock H a) := by
  rw [matrixSquareMass,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := h (Pi.single j 1)
  rw [revisedCore_block_energy H a hv] at hj
  simpa [directionAverage,directionTotal,Pi.single_apply,apply_ite,ite_pow,
    Matrix.mulVec_single_one,Matrix.col] using hj

theorem revisedCore_block_spectrum_sum (H : Matrix (Site W n) (Fin (m+1)) ℂ) (a : Fin n)
    (hv : (revisedCoreRead H a)ᴴ * revisedCoreRead H a = 1)
    {w : ℂ} (hw : ‖w‖^2 ≤ 1) (b : Fin (m+1) → ℝ)
    (h : ∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (revisedCoreRead H a *ᵥ v))) :
    ∑ j, b j ≤ 3 * matrixSquareMass (revisedCoreReadBlock H a) :=
  (revisedCore_block_spectrum_sum_sharp H a hv b h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (matrixSquareMass_nonneg _))

end NHBandPoisson
