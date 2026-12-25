module

public import NHBandPoisson.RevisedRingCube

/-! The periodic increment estimate in (C.1), with an exponential
factor retained in the discarded integral for the deleted-row law. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedRing

theorem tendsto_columnEta : Tendsto columnEta atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (eventually_columnLog.mono fun _ h ↦ columnEta_le_rate h) tendsto_columnDensityRate

private theorem tilted_rate {x : ℝ} (hx : 1 ≤ x) (h : 8*Real.exp 1 ≤ x) (K : ℕ) :
    8*Real.exp 1*x⁻¹^(K+5) ≤ 1/x^K := by
  have hx' := zero_lt_one.trans_le hx
  rw [inv_pow, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.trans (le_self_pow₀ hx (by decide))) (by positivity)

/-- Increasing the Gibbs tail exponent by K increases the constant of the
increment cube while preserving its scale. The actual profile is used
throughout, with no restriction on the spectral point inside the disk. -/
theorem exists_tilted_increment_exit {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (K : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W = m+2 → 4 ≤ k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z ∈ bulk δ,
      (∫⁻ y in (incrementCube (k+1) (C*columnEta W))ᶜ,
        ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y ∂pinnedIncrementMeasure k) ≤
      ENNReal.ofReal (1/(W:ℝ)^K) *
        ∫⁻ y, ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨r,L,P,W₀,hr,hL,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  let Q := P+(K:ℝ)/2
  let C := cubeConstant δ L Q
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hC : 0 < C := by unfold C cubeConstant; positivity
  have hlim : Tendsto (fun W ↦ C*columnEta W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnEta.const_mul C
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_columnLog,eventually_ge_atTop 4,eventually_ge_atTop W₀,
    hw.eventually_ge_atTop (8*Real.exp 1),hw.eventually_gt_atTop (2*(L+1)),
    hlim.eventually (gt_mem_nhds (lt_min hr zero_lt_one))]
    with W hl hW hw₀ hE hGap hR m k hmk hk hn z hz
  have hW₁ : 1 ≤ W := by omega
  have hsize : ((k+1:ℕ):ℝ) ≤ (W:ℝ)*((W:ℝ)*Real.log (2*(W:ℝ))) := by
    rw [sq] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl)
      (by positivity))
  have hρ := increment_radius hδ hL hQ hW₁ le_rfl hl (Nat.succ_pos k) hsize
  rw [show 2*Q+6 = 2*P+(((K+5:ℕ):ℝ)+1) by unfold Q; push_cast; ring] at hρ
  have he := tilted_rate (by exact_mod_cast hW₁ : 1 ≤ (W:ℝ)) hE K
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl)
  subst W
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref m k hw₀ hk z hz
  obtain ⟨hup,hlo⟩ := ringProfileWeight_compare_of_jacobian m k z hFG hGF
  have hη : 0 ≤ C*columnEta (m+2) := mul_nonneg hC.le (Real.sqrt_nonneg _)
  exact tilted_cube_tail_power (by omega : 2 ≤ K+5) hW hk hδ hδ'.le (sq_nonneg ‖z‖) hz hη
    (hR.le.trans (min_le_right _ _)) hL hP (by linarith only [hGap])
    (le_min hρ (hρ.trans (hR.le.trans (min_le_right _ _)))) hH
    (measurable_ringProfileWeight m k z) hLip hup fun y hy ↦
      hlo y (fun b ↦ (hy b).trans (hR.le.trans (min_le_left _ _)))

end NHBandPoisson.RevisedRing
