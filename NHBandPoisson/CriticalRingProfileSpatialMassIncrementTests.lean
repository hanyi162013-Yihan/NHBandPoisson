module

public import NHBandPoisson.CriticalRingProfileSpatialGaussianTests
public import NHBandPoisson.CriticalRingProfileMassIncrementEnergy
public import NHBandPoisson.ObservationDeviationFromConstant

/-! The empirical spatial law of the actual microscopic mass increments
is given by the Gaussian scaled locally by the sampled mass profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringProfileSpatialMassIncrementTest (k : ℕ) (W : ℝ) (H : unitInterval × ℝ → ℝ) (f : Path) : ℝ :=
  (((k+1:ℕ):ℝ)⁻¹)*(∑ j : Fin (k+1), H (quadraticRingSiteTime j,
    Real.sqrt W*(f (quadraticRingSiteTime (finRotate (k+1) j))-f (quadraticRingSiteTime j))))

theorem continuous_ringProfileSpatialMassIncrementTest (k : ℕ) (W : ℝ) {H : unitInterval × ℝ → ℝ}
    (hH : Continuous H) : Continuous (ringProfileSpatialMassIncrementTest k W H) := by
  unfold ringProfileSpatialMassIncrementTest
  refine (continuous_finsetSum _ (fun j _ ↦ ?_)).const_mul _
  exact hH.comp (continuous_const.prodMk
    (((continuous_eval_const _).sub (continuous_eval_const _)).const_mul _))

set_option maxHeartbeats 5500000 in
theorem abs_ringProfileSpatialMassIncrementTest_sub_linearization_le
    (k : ℕ) {W R : ℝ} (hW : 0 < W) (hR : 1 ≤ R) (hRs : R ≤ Real.sqrt W)
    {H : unitInterval × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) (f : Path)
    (hPos : ∀ j : Fin (k+1), 0 < f (quadraticRingSiteTime j))
    (hLog : ∀ j : Fin (k+1), |ringPathScaledLogEdge k W j f| ≤ R) :
    |ringProfileSpatialMassIncrementTest k W H f-ringProfileSpatialMassLinearizationTest k W H f f| ≤
      ((K:ℝ)*(R^3/Real.sqrt W))*‖f‖ := by
  let L := k+1
  let c := Real.sqrt W
  let t (j : Fin L) := quadraticRingSiteTime j
  let A (j : Fin L) := c*(f (t (finRotate L j))-f (t j))
  let Z (j : Fin L) := ringPathScaledLogEdge k W j f
  let B (j : Fin L) := f (t j)*Z j
  have hc : 0 < c := Real.sqrt_pos.mpr hW
  have hD (j : Fin L) : |A j-B j| ≤ (R^3/c)*‖f‖ := by
    have hEq : A j = f (t j)*scaledExpFirstDifference c 1 (Z j) := by
      symm
      exact mass_mul_scaledExpFirstDifference_log_sub hc (hPos j) (hPos (finRotate L j))
    rw [hEq,show B j = f (t j)*Z j from rfl,← mul_sub,abs_mul]
    have hErr := abs_scaledExpFirstDifference_sub_le hc (zero_le_one : (0:ℝ) ≤ 1) le_rfl (hLog j) hRs
    rw [one_mul] at hErr
    have hNorm : |f (t j)| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (t j)
    have hR₂ : R^2 ≤ R^3 := by
      simpa only [pow_succ] using (le_mul_of_one_le_right (sq_nonneg R) hR)
    exact (mul_le_mul hNorm (hErr.trans (div_le_div_of_nonneg_right hR₂ hc.le))
      (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  let X (j : Fin L) := H (t j,A j)-H (t j,B j)
  have hX (j : Fin L) : |X j| ≤ ((K:ℝ)*(R^3/c))*‖f‖ := by
    have h := hH.dist_le_mul (t j,A j) (t j,B j)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hD j) K.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  change |((L:ℝ)⁻¹)*(∑ j : Fin L, H (t j,A j))-((L:ℝ)⁻¹)*(∑ j : Fin L, H (t j,B j))| ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simpa only [one_mul] using abs_finWeightedAverage_le (Nat.succ_pos k)
    (fun _ ↦ (1:ℝ)) X zero_le_one (fun _ ↦ by rw [abs_one]) hX

set_option maxHeartbeats 11000000 in
theorem tendsto_measureReal_profileSpatialMassIncrementTest_sub_linearization
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {H : unitInterval × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialMassIncrementTest (k n) W H f-
        ringProfileSpatialMassLinearizationTest (k n) W H f f|}) atTop (𝓝 0) := by
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let R (n : ℕ) := microscopicLogEdgeCutoff (W n)
  let β (n : ℕ) := (K:ℝ)*((R n)^3/Real.sqrt (W n))
  have hβ : Tendsto β atTop (𝓝 0) := by
    simpa only [β,R,mul_zero] using (tendsto_microscopicLogEdgeCutoff_cube_div_sqrt hWidth).const_mul (K:ℝ)
  let B (n : ℕ) : Set Path := {f | ∃ j : Fin (k n+1), R n < |ringPathScaledLogEdge (k n) (W n) j f|}
  let D (n : ℕ) : Set Path := {f | ε < β n*(1+‖f‖^2)}
  have hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0) :=
    tendsto_measureReal_profileMicroscopicLogEdge_max_gt_cutoff m k hk hWidth hA hUpper r hr hr' hRadius
      U hU hSub hCount left
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hW (n : ℕ) : 1 ≤ W n := by dsimp [W]; exact_mod_cast (by omega : 1 ≤ m n+2)
  have hR₁ (n : ℕ) : 1 ≤ R n := Real.one_le_rpow (hW n) (by norm_num)
  have hβ₀ (n : ℕ) : 0 ≤ β n := mul_nonneg K.coe_nonneg
    (div_nonneg (pow_nonneg (zero_le_one.trans (hR₁ n)) _) (Real.sqrt_nonneg _))
  have hLim := hB.add ((hβ.mul_const (1+C)).div_const ε)
  rw [zero_mul,zero_div,add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hMom] with n hn
  let E (f : Path) := ringProfileSpatialMassIncrementTest (k n) (W n) H f-
    ringProfileSpatialMassLinearizationTest (k n) (W n) H f f
  have hNorm : Integrable (fun f : Path ↦ ‖f‖^2) (P n) ∧ (∫ f, ‖f‖^2 ∂P n) ≤ C := by
    have he : ringBlockMassJointMomentReadout (k n+1) 2 0 0 = fun f : Path ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    simpa only [he] using hn (left n)
  have hD : (P n).real (D n) ≤ β n*(1+C)/ε := by
    have hI : Integrable (fun f ↦ β n*(1+‖f‖^2)) (P n) :=
      ((integrable_const (1:ℝ)).add hNorm.1).const_mul _
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P n)
      (ae_of_all _ fun f ↦ mul_nonneg (hβ₀ n) (by positivity)) hI ε
    have hSub : D n ⊆ {f | ε ≤ β n*(1+‖f‖^2)} := fun f hf ↦
      show ε ≤ β n*(1+‖f‖^2) from le_of_lt (show ε < β n*(1+‖f‖^2) from hf)
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    refine ((mul_le_mul_of_nonneg_left (measureReal_mono hSub) hε.le).trans h).trans ?_
    rw [integral_const_mul,integral_add (integrable_const _) hNorm.1,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hNorm.2) (hβ₀ n)
  have hAE : ∀ᵐ f ∂P n, ∀ j : Fin (k n+1), 0 < f (quadraticRingSiteTime j) :=
    ae_all_iff.mpr fun j ↦ ae_ringWindowScaledMassProbability_eval_pos (W := m n+2)
      (k n) (left n) (U n) (quadraticRingSiteTime j)
  have hSub : {f | ε < |E f|} ≤ᵐ[P n] B n ∪ D n := by
    filter_upwards [hAE] with f hf he
    by_cases hb : f ∈ B n
    · exact Or.inl hb
    · apply Or.inr
      have hz (j : Fin (k n+1)) : |ringPathScaledLogEdge (k n) (W n) j f| ≤ R n :=
        le_of_not_gt fun h ↦ hb ⟨j,h⟩
      have hApp := abs_ringProfileSpatialMassIncrementTest_sub_linearization_le (k n)
        (zero_lt_one.trans_le (hW n)) (hR₁ n) (microscopicLogEdgeCutoff_le_sqrt (hW n)) hH f hf hz
      have hn₁ : ‖f‖ ≤ 1+‖f‖^2 := by nlinarith only [sq_nonneg (‖f‖-1)]
      exact (show ε < |E f| from he).trans_le (hApp.trans (mul_le_mul_of_nonneg_left hn₁ (hβ₀ n)))
  have h₁ : (P n).real {f | ε < |E f|} ≤ (P n).real (B n ∪ D n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
  exact h₁.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hD))

set_option maxHeartbeats 10000000 in
theorem tendsto_measureReal_profileSpatialMassIncrementTest_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) {H : unitInterval × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialMassIncrementTest (k n) ((m n+2:ℕ):ℝ) H f-
        ringSpatialGaussianMassLimit hH.continuous hB f|}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let X (n : ℕ) := ringProfileSpatialMassIncrementTest (k n) ((m n+2:ℕ):ℝ) H
  let Y (n : ℕ) (f : Path) := ringProfileSpatialMassLinearizationTest (k n) ((m n+2:ℕ):ℝ) H f f
  let F := ringSpatialGaussianMassLimit hH.continuous hB
  exact tendsto_measureReal_abs_sub_gt_of_trans P X Y (fun _ ↦ F)
    (fun _ hb ↦ tendsto_measureReal_profileSpatialMassIncrementTest_sub_linearization
      m k hk hK hWidth hA hUpper r hr hr' hRadius U hU hSub hCount left hH hb)
    (fun _ hb ↦ tendsto_measureReal_profileSpatialMassLinearizationTest_random_sub_gaussian
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ hH hB hb) hε

end NHBandPoisson
