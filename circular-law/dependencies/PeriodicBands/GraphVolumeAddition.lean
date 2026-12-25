module

public import PeriodicBands.GraphVolumeBlockFactors

/-! # The graph-volume addition estimate in equation C.5 -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem graphLogVolume_le_of_energy_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) {K : ℝ} (hK : 0 < K)
    (hEnergy : gramEnergy A ≤ K * gramEnergy B) :
    graphLogVolume A ≤ graphLogVolume B + Real.log K / 2 := by
  have hLog := Real.log_le_log (gramEnergy_pos A) hEnergy
  rw [Real.log_mul hK.ne' (gramEnergy_pos B).ne'] at hLog
  simp only [graphLogVolume_eq_half_log_gramEnergy]
  linarith

theorem graphAdditionRowFactor_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    gramEnergy (graphAdditionRowFactor A) ≤ (2 : ℝ) ^ Fintype.card ι * gramEnergy A := by
  change (Matrix.det (1 + (graphAdditionRowFactor A).conjTranspose * graphAdditionRowFactor A)).re ≤ _
  rw [graphAdditionRowFactor_gram_det]
  have h := positive_det_two_one_add_le (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A)
  rw [Matrix.det_one_add_mul_comm A A.conjTranspose] at h
  exact h

theorem graphAdditionColumnFactor_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    gramEnergy (graphAdditionColumnFactor A) ≤ (2 : ℝ) ^ Fintype.card ι * gramEnergy A := by
  change (Matrix.det (1 + (graphAdditionColumnFactor A).conjTranspose * graphAdditionColumnFactor A)).re ≤ _
  rw [graphAdditionColumnFactor_gram_det]
  exact positive_det_two_one_add_le (A.conjTranspose * A) (Matrix.posSemidef_conjTranspose_mul_self A)

theorem graphLogVolume_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A B : Matrix ι ι ℂ) :
    graphLogVolume (A + B) ≤ graphLogVolume A + graphLogVolume B + (Fintype.card ι : ℝ) * Real.log 2 := by
  letI : LinearOrder (ι ⊕ ι) := LinearOrder.lift' (Fintype.equivFin (ι ⊕ ι)) (Fintype.equivFin _).injective
  have hProduct := graphLogVolume_mul_le (graphAdditionRowFactor A) (graphAdditionColumnFactor B)
  rw [graphAddition_factorization, zeroBlockExtension_graphLogVolume] at hProduct
  have hRow := graphLogVolume_le_of_energy_bound (graphAdditionRowFactor A) A
    (show 0 < (2 : ℝ) ^ Fintype.card ι by positivity) (graphAdditionRowFactor_energy_le A)
  have hColumn := graphLogVolume_le_of_energy_bound (graphAdditionColumnFactor B) B
    (show 0 < (2 : ℝ) ^ Fintype.card ι by positivity) (graphAdditionColumnFactor_energy_le B)
  rw [Real.log_pow] at hRow hColumn
  linarith

end PeriodicBands
