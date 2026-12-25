module

public import NHBandPoisson.CrossoverCenterPhysicalLocalResponses
public import NHBandPoisson.CrossoverPinnedRelativeFrame
public import NHBandPoisson.CrossoverSpatialRegularInverses

/-! The three-site ordinary covariance inherits a uniform inverse bound
from bounded positive frames on a shrinking chart. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 3600000 in
theorem crossoverCenterPhysical_ordinary_covariance_le
    (x : X[l]) (hl : 3≤l+1) {K s : ℝ} (hK : 0≤K) (hs : 0≤s)
    (hTube : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K)
    (hStep : ∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s)
    (hSmall : s≤1/8) (hPert : 8*K^4*s≤1/2) (i : J[l]) :
    let h := ginibreFramePhysicalPrefix x
    let F₀ := ginibreFrameSiteMass h
    let S := (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)
    ‖F₀ i‖≤K^2 ∧ IsUnit S.det ∧ ‖S⁻¹‖≤2*K^2 := by
  intro h F₀ S
  have hStepH (t : J[l]) : ‖h (finRotate (l+1) t)-h t‖≤4*K*s := by
    have h₀ := norm_ginibreFramePhysicalPrefix_step_le x (fun j ↦ (hStep j).trans hSmall) t
    refine h₀.trans ?_
    calc
      _ ≤ K*(4*s) := mul_le_mul (hTube t).1 (mul_le_mul_of_nonneg_left (hStep t) (by norm_num))
        (mul_nonneg (by norm_num) (ginibreFrameCoordinateSize_nonneg _)) hK
      _ = _ := by ring
  have hGram (t : J[l]) (ht : cyclicBlockDistance i t≤1) : ‖F₀ t-F₀ i‖≤8*K^2*s := by
    have hDist : (cyclicBlockDistance t i:ℝ)≤1 := by
      rw [cyclicBlockDistance_comm t i]
      exact_mod_cast ht
    have hDiff := (norm_sub_le_cyclicBlockDistance_mul_of_neighbor h _ hStepH t i).trans
      ((mul_le_mul_of_nonneg_left hDist (by positivity : 0≤4*K*s)).trans_eq (mul_one _))
    change ‖h t*(h t)ᴴ-h i*(h i)ᴴ‖≤_
    rw [show h t*(h t)ᴴ-h i*(h i)ᴴ=(h t-h i)*(h t)ᴴ+h i*(h t-h i)ᴴ by
      rw [Matrix.conjTranspose_sub]; noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
    calc
      _ ≤ (4*K*s)*K+K*(4*K*s) := add_le_add
        (mul_le_mul hDiff (hTube t).1 (norm_nonneg _) (by positivity))
        (mul_le_mul (hTube i).1 hDiff (norm_nonneg _) hK)
      _ = _ := by ring
  have hS : ‖S-F₀ i‖≤8*K^2*s := by
    refine norm_ginibreRingWeightedGram_sub_le hl F₀ i i (by positivity) fun t ht ↦ ?_
    apply hGram t
    apply cyclicBlockDistance_le_one_of_adjacent
    by_contra! hn
    exact ht (by simp [ginibreRingOrdinaryWeight,hn])
  have hF : IsUnit (F₀ i).det := by
    change IsUnit (h i*(h i)ᴴ).det
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact (ginibreFramePhysicalPrefix_isUnit_det x i).mul (ginibreFramePhysicalPrefix_isUnit_det x i).star
  have hFinv : ‖(F₀ i)⁻¹‖≤K^2 := by
    change ‖(h i*(h i)ᴴ)⁻¹‖≤_
    rw [Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    exact mul_le_mul (hTube i).2 (hTube i).2 (norm_nonneg _) hK
  have hPert' : ‖(F₀ i)⁻¹‖*‖S-F₀ i‖≤1/2 := by
    refine (mul_le_mul hFinv hS (norm_nonneg _) (sq_nonneg _)).trans ?_
    exact (show K^2*(8*K^2*s)=8*K^4*s by ring).trans_le hPert
  obtain ⟨hSunit,hSinv,_⟩ := isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation (F₀ i) S hF hPert'
  refine ⟨?_,hSunit,hSinv.trans (mul_le_mul_of_nonneg_left hFinv two_pos.le)⟩
  change ‖h i*(h i)ᴴ‖≤_
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,pow_two]
  exact mul_le_mul (hTube i).1 (hTube i).1 (norm_nonneg _) hK

end NHBandPoisson
