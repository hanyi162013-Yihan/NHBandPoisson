module

public import NHBandPoisson.CriticalRingProfileWeightedLogEnergy
public import NHBandPoisson.CriticalRingWindowMicroscopicMassTangent

/-! On the high-probability event of uniformly small log increments,
Taylor expansion compares the mass and log energy readouts. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem abs_scaled_massIncrement_sq_sub_log_sq_le {x y c R : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hR : |c*(Real.log y-Real.log x)| ≤ R) (hRc : R ≤ c) :
    |(c*(y-x))^2-(x*(c*(Real.log y-Real.log x)))^2| ≤ x^2*(3*R^3/c) := by
  let z := c*(Real.log y-Real.log x)
  let D := scaledExpFirstDifference c 1 z
  have hEq : x*D = c*(y-x) := mass_mul_scaledExpFirstDifference_log_sub hc hx hy
  have hD := abs_scaledExpFirstDifference_sub_le hc (zero_le_one : (0:ℝ) ≤ 1) le_rfl hR hRc
  have hD' := abs_scaledExpFirstDifference_le hc (zero_le_one : (0:ℝ) ≤ 1) le_rfl hR hRc
  rw [one_mul] at hD
  have hR₀ : 0 ≤ R := (abs_nonneg z).trans hR
  have hSum : |D+z| ≤ 3*R :=
    (abs_add_le _ _).trans ((add_le_add hD' hR).trans_eq (by ring))
  change |(c*(y-x))^2-(x*z)^2| ≤ _
  rw [← hEq,mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg x)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  rw [show D^2-z^2 = (D-z)*(D+z) by ring,abs_mul]
  exact (mul_le_mul hD hSum (abs_nonneg _) (by positivity)).trans_eq (by ring)

def ringProfileSpatialMassIncrementEnergy (k : ℕ) (W : ℝ) (φ f : Path) : ℝ :=
  (((k+1:ℕ):ℝ)⁻¹)*(∑ j : Fin (k+1), φ (quadraticRingSiteTime j)*
    (Real.sqrt W*(f (quadraticRingSiteTime (finRotate (k+1) j))-f (quadraticRingSiteTime j)))^2)

theorem continuous_ringProfileSpatialMassIncrementEnergy (k : ℕ) (W : ℝ) (φ : Path) :
    Continuous (ringProfileSpatialMassIncrementEnergy k W φ) := by
  unfold ringProfileSpatialMassIncrementEnergy
  refine (continuous_finsetSum _ fun j _ ↦ ?_).const_mul _
  exact (((continuous_eval_const _).sub (continuous_eval_const _)).const_mul _ |>.fun_pow 2).const_mul _

theorem ringProfileSpatialMassIncrementEnergy_eq_sum (k : ℕ) {W : ℝ} (hW : 0 ≤ W) (φ f : Path) :
    ringProfileSpatialMassIncrementEnergy k W φ f =
      (W/((k+1:ℕ):ℝ))*(∑ j : Fin (k+1), φ (quadraticRingSiteTime j)*
        (f (quadraticRingSiteTime (finRotate (k+1) j))-f (quadraticRingSiteTime j))^2) := by
  unfold ringProfileSpatialMassIncrementEnergy
  simp_rw [mul_pow,Real.sq_sqrt hW,mul_left_comm (φ _),← Finset.mul_sum]
  ring

set_option maxHeartbeats 6000000 in
theorem abs_ringProfileSpatialMassIncrementEnergy_sub_weightedLog_le
    (k : ℕ) {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) (hRc : R ≤ Real.sqrt W) (φ f : Path)
    (hf : ∀ j : Fin (k+1), 0 < f (quadraticRingSiteTime j))
    (hZ : ∀ j : Fin (k+1), |ringPathScaledLogEdge k W j f| ≤ R) :
    |ringProfileSpatialMassIncrementEnergy k W φ f-ringProfileMassWeightedLogEnergy k W φ f| ≤
      (‖φ‖*(3*R^3/Real.sqrt W))*‖f‖^2 := by
  let L := k+1
  let c := Real.sqrt W
  let X (j : Fin L) := f (quadraticRingSiteTime j)
  let Y (j : Fin L) := f (quadraticRingSiteTime (finRotate L j))
  let z (j : Fin L) := ringPathScaledLogEdge k W j f
  let w (j : Fin L) := φ (quadraticRingSiteTime j)
  let F (j : Fin L) := (c*(Y j-X j))^2-(X j*z j)^2
  let B := 3*R^3/c
  have hc : 0 < c := Real.sqrt_pos.mpr hW
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hPoint (j : Fin L) : |F j| ≤ B*‖f‖^2 := by
    have h := abs_scaled_massIncrement_sq_sub_log_sq_le (hf j) (hf _) hc (hZ j) hRc
    have hX : |X j| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (quadraticRingSiteTime j)
    have hX₂ : (X j)^2 ≤ ‖f‖^2 := by
      rw [← sq_abs (X j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hX 2
    change |F j| ≤ (X j)^2*B at h
    exact h.trans ((mul_le_mul_of_nonneg_right hX₂ hB).trans_eq (mul_comm _ _))
  have hw (j : Fin L) : |w j| ≤ ‖φ‖ := by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (quadraticRingSiteTime j)
  have hDiff : ringProfileSpatialMassIncrementEnergy k W φ f-ringProfileMassWeightedLogEnergy k W φ f =
      ((L:ℝ)⁻¹)*(∑ j, w j*F j) := by
    unfold ringProfileSpatialMassIncrementEnergy ringProfileMassWeightedLogEnergy
      ringProfileSpatialLogEnergy ringProfileMassSquaredWeight ringScaledLogEdgeWeightedAverage
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change w j*(c*(Y j-X j))^2-(w j*(X j)^2)*(z j)^2 = w j*F j
    dsimp [F]
    ring
  rw [hDiff]
  have hh := abs_finWeightedAverage_le (Nat.succ_pos k) w F (norm_nonneg φ) hw hPoint
  refine hh.trans_eq ?_
  unfold B c
  ring

end NHBandPoisson
