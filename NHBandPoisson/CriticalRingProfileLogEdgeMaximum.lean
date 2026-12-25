module

public import NHBandPoisson.RingProfileMicroscopicMassEnergy

/-! Uniform high moments control the largest microscopic log edge
at the cutoff needed for a uniform Taylor comparison. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def microscopicLogEdgeCutoff (W : ℝ) : ℝ := W^(1/8:ℝ)

theorem microscopicLogEdgeCutoff_pow_sixteen {W : ℝ} (hW : 0 ≤ W) :
    (microscopicLogEdgeCutoff W)^16 = W^2 := by
  unfold microscopicLogEdgeCutoff
  rw [← Real.rpow_mul_natCast hW]
  norm_num [Real.rpow_natCast]

theorem microscopicLogEdgeCutoff_le_sqrt {W : ℝ} (hW : 1 ≤ W) :
    microscopicLogEdgeCutoff W ≤ Real.sqrt W := by
  rw [microscopicLogEdgeCutoff,Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)

theorem tendsto_microscopicLogEdgeCutoff_cube_div_sqrt {W : ℕ → ℝ}
    (hW : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ (microscopicLogEdgeCutoff (W n))^3/Real.sqrt (W n)) atTop (𝓝 0) := by
  have hP := (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp hW
  apply (tendsto_inv_atTop_zero.comp hP).congr'
  filter_upwards [hW.eventually_ge_atTop (1:ℝ)] with n hn
  have hp : 0 < W n := zero_lt_one.trans_le hn
  change ((W n)^(1/8:ℝ))⁻¹ = (microscopicLogEdgeCutoff (W n))^3/Real.sqrt (W n)
  rw [← Real.rpow_neg hp.le,microscopicLogEdgeCutoff,← Real.rpow_mul_natCast hp.le,
    Real.sqrt_eq_rpow,← Real.rpow_sub hp]
  norm_num

set_option maxHeartbeats 9200000 in
theorem tendsto_measureReal_profileMicroscopicLogEdge_max_gt_cutoff
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ∃ j : Fin (k n+1), microscopicLogEdgeCutoff W < |ringPathScaledLogEdge (k n) W j f|})
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_abs_ringWindowPhysicalLogEdge_pow_le
    m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount 16
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  have hE : Tendsto (fun n ↦ C*A/W n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp hWidth).const_mul (C*A)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hE
  filter_upwards [hMom,hUpper,hCount] with n hn hRatio hPos
  let R := microscopicLogEdgeCutoff (W n)
  let P := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) : Measure (Fin (L n) → ℝ))
  let Q := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let G (f : Path) (j : Fin (L n)) := f (quadraticRingSiteTime j)
  let Z (j : Fin (L n)) := ringScaledLogMassEdge (W n) j
  let V (j : Fin (L n)) : Set (Fin (L n) → ℝ) := {x | R < |Z j x|}
  have hW : 0 < W n := by dsimp [W]; positivity
  have hR : 0 < R := Real.rpow_pos_of_pos hW _
  have hR₁ : R^16 = (W n)^2 := microscopicLogEdgeCutoff_pow_sixteen hW.le
  have hG : Measurable G := measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_eval _
  have hMap : Q.map G = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) (left n) (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos)
  have hV (j : Fin (L n)) : MeasurableSet (V j) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_ringScaledLogMassEdge _ _))
  have hPer (j : Fin (L n)) : P.real (V j) ≤ C/(W n)^2 := by
    rw [← hR₁]
    apply (le_div_iff₀ (pow_pos hR 16)).mpr
    rw [mul_comm]
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun x ↦ pow_nonneg (abs_nonneg (Z j x)) 16) (hn (left n) j).1 (R^16)
    refine ((mul_le_mul_of_nonneg_left (measureReal_mono ?_) (pow_nonneg hR.le 16)).trans h).trans (hn (left n) j).2
    intro x hx
    exact pow_le_pow_left₀ hR.le (le_of_lt (show R < |Z j x| from hx)) 16
  have hEvent : {f | ∃ j : Fin (L n), R < |ringPathScaledLogEdge (k n) (W n) j f|} =
      G ⁻¹' (⋃ j, V j) := by
    ext f
    simp only [mem_ofPred_eq,mem_preimage,mem_iUnion]
    rfl
  change Q.real {f | ∃ j : Fin (L n), R < |ringPathScaledLogEdge (k n) (W n) j f|} ≤ _
  rw [hEvent,← map_measureReal_apply hG (MeasurableSet.iUnion hV),hMap]
  calc
    _ ≤ ∑ j, P.real (V j) := measureReal_iUnion_fintype_le V
    _ ≤ ∑ _ : Fin (L n), C/(W n)^2 := Finset.sum_le_sum fun j _ ↦ hPer j
    _ = (C*((L n:ℝ)/W n))/W n := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [hW.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hC.le) hW.le

end NHBandPoisson
