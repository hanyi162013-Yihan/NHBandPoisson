module

public import NHBandPoisson.CrossoverIidGaussianOpenPathLaw
public import NHBandPoisson.CrossoverScalarWickFilter

/-! The cyclic filter changes open path prefixes by its effective
scalar factor plus the same boundary error as for the centered path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverCyclicGaussianOpenPathSample (κ ρ : ℝ) (l : ℕ) (x : Fin (l+1) → ℝ) : P :=
  (Real.sqrt κ)⁻¹ • crossoverIidGaussianOpenPathSample l ((cyclicInnovationMatrix ρ (l+1))⁻¹ *ᵥ x)

theorem sum_cyclicInnovationMatrix_mulVec (ρ : ℝ) {L : ℕ} (x : Fin L → ℝ) :
    (∑ i, (cyclicInnovationMatrix ρ L *ᵥ x) i) = (1-ρ)*(∑ i, x i) := by
  simp only [cyclicInnovationMatrix_mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [(finRotate L).symm.sum_comp x, sub_mul, one_mul]

theorem sum_cyclicInnovationMatrix_inv_mulVec {ρ : ℝ} (hρ : |ρ|<1) {L : ℕ} (x : Fin L → ℝ) :
    (∑ i, ((cyclicInnovationMatrix ρ L)⁻¹ *ᵥ x) i) = (1-ρ)⁻¹*(∑ i, x i) := by
  let M := cyclicInnovationMatrix ρ L
  let y := M⁻¹ *ᵥ x
  have hDet := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_cyclicInnovationMatrix hρ L)
  have hMy : M *ᵥ y = x := by unfold y; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hDet, Matrix.one_mulVec]
  have h := sum_cyclicInnovationMatrix_mulVec ρ y
  change (∑ i, (M *ᵥ y) i) = _ at h
  rw [hMy] at h
  have hp : 1-ρ ≠ 0 := (sub_pos.mpr ((le_abs_self ρ).trans_lt hρ)).ne'
  change (∑ i, y i) = _
  rw [h, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

theorem crossoverIidGaussianOpenPathSample_eq_centered_add_endpoint (l : ℕ) (x : Fin (l+1) → ℝ) :
    crossoverIidGaussianOpenPathSample l x =
      ringIidGaussianPathSample l x +
        ((Real.sqrt (l+1 : ℕ))⁻¹*(∑ i, x i)) • unitIntervalTime := by
  unfold crossoverIidGaussianOpenPathSample ringIidGaussianPathSample
  rw [quadraticOpenInterpolatedPath_eq_centered_add_endpoint]
  simp only [openBulkPathFromEndpoint, quadraticOpenEndpointSum_apply]

theorem crossoverCyclicGaussianOpenPathSample_sub_eq_centered {ρ κ : ℝ} (hρ : |ρ|<1)
    (l : ℕ) (x : Fin (l+1) → ℝ) :
    crossoverCyclicGaussianOpenPathSample κ ρ l x -
      ((Real.sqrt κ)⁻¹/(1-ρ)) • crossoverIidGaussianOpenPathSample l x =
    ringCyclicGaussianPathSample κ ρ l x -
      ((Real.sqrt κ)⁻¹/(1-ρ)) • ringIidGaussianPathSample l x := by
  unfold crossoverCyclicGaussianOpenPathSample ringCyclicGaussianPathSample
  simp only [crossoverIidGaussianOpenPathSample_eq_centered_add_endpoint, smul_add, smul_smul,
    sum_cyclicInnovationMatrix_inv_mulVec hρ]
  have h (a b c d : ℝ) : a*(b*(c*d)) = (a*c)*(b*d) := by ring
  rw [h ((Real.sqrt κ)⁻¹) _ ((1-ρ)⁻¹) _, ← div_eq_mul_inv]
  abel

theorem norm_crossoverCyclicGaussianOpenPathSample_sub_le {δ κ ρ : ℝ} (hδ : 0<δ)
    (hκ : (1:ℝ)/9 ≤ κ) (hρ : |ρ| ≤ 1-δ/2) (l : ℕ) (x : Fin (l+1) → ℝ) :
    ‖crossoverCyclicGaussianOpenPathSample κ ρ l x -
      ((Real.sqrt κ)⁻¹/(1-ρ)) • crossoverIidGaussianOpenPathSample l x‖ ≤
      (24/δ^2)*(‖x‖/Real.sqrt (l+1 : ℕ)) := by
  rw [crossoverCyclicGaussianOpenPathSample_sub_eq_centered (by linarith)]
  exact norm_ringCyclicGaussianPathSample_sub_le hδ hκ hρ l x

theorem crossoverIidGaussianOpenPathSample_filter_eq {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ' : δ≤1) (hBulk : q≤1-δ) {l : ℕ} (hl : 1≤l) (x : Fin (l+1) → ℝ) :
    let L := l+1
    crossoverIidGaussianOpenPathSample l
      (crossoverFilteredInnovation (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L) x) =
    crossoverCyclicGaussianOpenPathSample (crossoverScalarARScale q) (crossoverScalarARParameter q) l x := by
  intro L
  rw [← crossoverScalarAR_innovation_mulVec_eq_filtered hq hδ hδ' hBulk (by omega : 2≤l+1) x]
  unfold crossoverIidGaussianOpenPathSample crossoverCyclicGaussianOpenPathSample cyclicGaussianInnovationMatrix
  rw [Matrix.smul_mulVec, WithLp.toLp_smul]
  simp only [one_mul, map_smul, crossoverIidGaussianOpenPathSample]

end NHBandPoisson
