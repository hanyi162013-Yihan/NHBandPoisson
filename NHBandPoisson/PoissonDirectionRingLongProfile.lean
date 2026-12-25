module

public import NHBandPoisson.PoissonDirectionRingLongShare
public import NHBandPoisson.PoissonDirectionRingProfile

/-! Exponential control of the actual tilted Jacobian on the bad
periodic profiles. The powers from the two prefactor comparisons
are absorbed by reducing the exponential length rate. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson.DirectionRing

private theorem long_prefactor_rate {n : ℕ} (hn : 0 < n) {P t s : ℝ}
    (h : 2*Real.exp 1*(n:ℝ)^(2*P)*Real.exp t ≤ Real.exp s) :
    let a := ENNReal.ofReal ((n:ℝ)^P)
    a * (ENNReal.ofReal (Real.exp t) * (2 * (ENNReal.ofReal (Real.exp 1)*a))) ≤
      ENNReal.ofReal (Real.exp s) := by
  intro a
  unfold a
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [two_mul P,Real.rpow_add (by positivity : (0:ℝ)<n)] at h
  exact ENNReal.ofReal_le_ofReal (le_trans (by apply le_of_eq; ring) h)

set_option maxHeartbeats 1100000 in
theorem long_profile_tail {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ Real.exp (b*W) → ∀ z∈bulk δ, ∀ i : Fin (k+1), ∀ u ∈ Ioo (0:ℝ) 1,
        (∫⁻ y in bad (k+1) (‖z‖^2) c,
          (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
            shareFactor W (tilt i (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal (Real.exp (-b*W)) *
            ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨r,L,P,W₀,hr,hL,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  have hL' : 0 ≤ L+1 := by positivity
  obtain ⟨c,hc,d,hd,hs⟩ := long_share_bad hδ hδ'.le hL'
  obtain ⟨a,ha,he⟩ := absorb_dimension hd (by positivity : 0 < 2*Real.exp 1) (by positivity : 0 ≤ 2*P)
  obtain ⟨v,hv,hvW⟩ := long_cube_radius (L:=L+1) hδ hP hr
  let b := min a v
  have hb : 0 < b := lt_min ha.1 hv
  refine ⟨c,hc,b,hb,?_⟩
  have hw := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop W₀,hs,he,hvW,
    hw.eventually_gt_atTop (2*(L+1))] with W hW hw₀ hs he hvW hGap m k hmk hk hn z hz i u hu
  have hn' (x : ℝ) (h : b ≤ x) : ((k+1:ℕ):ℝ) ≤ Real.exp (x*W) :=
    hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  have hρ := hvW (k+1) (by omega) (hn' v (min_le_right _ _))
  have hgain := (he (k+1) (by omega) (hn' a (min_le_left _ _))).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left a v)) (Nat.cast_nonneg _)))
  let μ := pinnedIncrementMeasure k
  let q := ‖z‖^2
  let A := ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)
  let F := ringProfileWeight m k z
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref m k (by omega) hk z hz
  obtain ⟨h₁,h₂⟩ := ringProfileWeight_compare_of_jacobian m k z hFG hGF
  let H' (y : RingIncrements (k+1)) := H y+‖y.val‖
  let G := gibbsWeight (fun _ ↦ q) W H'
  have hH' : Measurable H' := hH.add measurable_subtype_coe.norm
  have hLip' (y v : RingIncrements (k+1)) : H' y-H' v ≤ (L+1)*∑ j, |y.val j-v.val j| := by
    unfold H'
    linarith only [hLip y v,incrementNorm_sub_le_sum_abs y v]
  have hEq (y) : G y = ENNReal.ofReal (Real.exp ‖y.val‖)*
      NHBandPoisson.gibbsWeight q W H y := by
    change ENNReal.ofReal (Real.exp (-(W:ℝ)*NHBandPoisson.periodicEnergy q y.val+
      (H y+‖y.val‖))) = _
    rw [show -(W:ℝ)*NHBandPoisson.periodicEnergy q y.val+(H y+‖y.val‖)=
      ‖y.val‖+(-(W:ℝ)*NHBandPoisson.periodicEnergy q y.val+H y) by ring,
      Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  have hUp (y) : ENNReal.ofReal (Real.exp ‖y.val‖)*F y ≤ A * G y := by
    rw [hEq,mul_left_comm A]
    apply mul_le_mul' le_rfl
    unfold A
    rw [hmk]
    exact h₁ y
  have hLow' (y) (hy : y ∈ incrementCube (k+1) (min r 1)) :
      G y ≤ (ENNReal.ofReal (Real.exp 1)*A)*F y := by
    rw [hEq,mul_assoc]
    have hy₁ : ‖y.val‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦
      (Real.norm_eq_abs _).trans_le ((hy j).trans (min_le_right _ _))
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy₁))
    unfold A
    rw [hmk]
    exact h₂ y (fun j ↦ (hy j).trans (min_le_left _ _))
  have hF := measurable_ringProfileWeight m k z
  have hq : q ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  obtain ⟨hFin,hZ⟩ := cube_normalizer hW hk hδ hδ'.le hq.1 hq.2 hL' hP
    (by linarith only [hGap]) (le_min hρ (hρ.trans (min_le_right _ _))) hH' hF hLip' hLow'
  let R := shareFactor W (tilt i q) u
  have hG : Measurable G := measurable_gibbsWeight _ _ hH'
  have hU : Measurable R := measurable_shareFactor _ (measurable_tilt i q) _
  have hTail : (∫⁻ y in bad (k+1) q c,R y ∂μ.withDensity G) ≤
      ENNReal.ofReal (Real.exp (-d*W)) * (μ.withDensity G) univ :=
    hs i (by omega) (hn' d ((min_le_left a v).trans ha.2)) q hq μ H' hH' hLip' u hu
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hG hU (measurableSet_bad ..)] at hTail
  refine le_trans (b := ∫⁻ y in bad (k+1) q c,A*(G*R) y ∂μ)
    (lintegral_mono fun y ↦ by rw [Pi.mul_apply,← mul_assoc]; exact mul_le_mul' (hUp y) le_rfl) ?_
  rw [lintegral_const_mul _ (hG.mul hU)]
  refine (mul_le_mul' le_rfl (hTail.trans (mul_le_mul' le_rfl hZ))).trans ?_
  refine le_trans ?_ (mul_le_mul' (long_prefactor_rate (by positivity) hgain) le_rfl)
  apply le_of_eq
  dsimp only [A]
  ac_rfl

end NHBandPoisson.DirectionRing
