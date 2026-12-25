module

public import NHBandPoisson.PoissonDirectionRingLargeShare
public import NHBandPoisson.PoissonDirectionRingNormalizer

/-! Transfer the uniform tail to the periodic profile weight. The factor
exp ‖y‖ pays for the marked Jacobian in the row regression. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


open RevisedRing
open scoped Topology

theorem measurable_shareFactor {Ω : Type*} [MeasurableSpace Ω] (W : ℕ) {t : Ω → ℝ}
    (ht : Measurable t) (u : ℝ) : Measurable (shareFactor W t u) :=
  measurable_const.mul (ENNReal.measurable_ofReal.comp (ht.const_mul (u*W)).exp)

private theorem prefactor_rate {W n : ℕ} (hW : 2*Real.exp 1 ≤ (W:ℝ)) (hn : (n:ℝ) ≤ (W:ℝ)^2)
    {P : ℝ} (hP : 0 ≤ P) (A : ℝ) :
    let a := ENNReal.ofReal (((W*n:ℕ):ℝ)^P)
    a * (ENNReal.ofReal ((W:ℝ)^(-(A+6*P+1))) *
      (2 * (ENNReal.ofReal (Real.exp 1)*a))) ≤ ENNReal.ofReal ((W:ℝ)^(-A)) := by
  intro a
  have hWp : 0 < (W:ℝ) := lt_of_lt_of_le (by positivity) hW
  have hN : ((W*n:ℕ):ℝ) ≤ (W:ℝ)^3 := by rw [Nat.cast_mul]; nlinarith
  have h : a ≤ ENNReal.ofReal ((W:ℝ)^(3*P)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_mul hWp.le,Real.rpow_ofNat]
    exact Real.rpow_le_rpow (by positivity) hN hP
  refine (mul_le_mul' h (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)))).trans ?_
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc 2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hW (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_comm (W:ℝ) ((W:ℝ)^(3*P)),← Real.rpow_add_one hWp.ne' (3*P),
    ← Real.rpow_add hWp, ← Real.rpow_add hWp]
  congr 1
  ring

set_option maxHeartbeats 1100000 in
theorem profile_tail_control {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ A : ℝ, ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z∈bulk δ, ∀ i : Fin (k+1), ∀ u ∈ Ioo (0:ℝ) 1,
        ∀ S : Set (RingIncrements (k+1)), MeasurableSet S →
        (S = bad (k+1) (‖z‖^2) c ∨ D*Real.log W ≤ u*W) →
        (∫⁻ y in S,
          (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
            shareFactor W (tilt i (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal ((W:ℝ)^(-A)) *
            ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨r,L,P,W₀,hr,hL,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  let T := cubeConstant δ L P
  have hL' : 0 ≤ L+1 := by positivity
  obtain ⟨c,hc,hs⟩ := share_bad_all hδ hδ'.le hL'
  refine ⟨c,hc,fun A ↦ ?_⟩
  obtain ⟨D,hD,hLarge⟩ := share_large hδ hδ'.le hL' (A+6*P+1)
  refine ⟨D,hD,?_⟩
  have hlim : Tendsto (fun W ↦ T*columnEta W) atTop (𝓝 0) := by
    have hη : Tendsto columnEta atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (eventually_columnLog.mono fun _ h ↦ columnEta_le_rate h) tendsto_columnDensityRate
    simpa only [mul_zero] using hη.const_mul T
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_columnLog,eventually_ge_atTop 4,eventually_ge_atTop W₀,hs (A+6*P+1),hLarge,
    hw.eventually_ge_atTop (2*Real.exp 1),hw.eventually_gt_atTop (2*(L+1)),
    hlim.eventually (gt_mem_nhds (lt_min hr zero_lt_one))]
    with W hl hW hw₀ hs hLarge hE hGap hR m k hmk hk hn z hz i u hu S hS hCase
  let μ := pinnedIncrementMeasure k
  let q := ‖z‖^2
  let a := ENNReal.ofReal (((W*(k+1):ℕ):ℝ)^P)
  let F := ringProfileWeight m k z
  have hp : 0<W := by omega
  have hsize : ((k+1:ℕ):ℝ) ≤ (W:ℝ)*((W:ℝ)*Real.log (2*(W:ℝ))) :=
    hn.trans (by rw [← mul_assoc,← sq]; exact le_mul_of_one_le_right (by positivity) hl)
  have hρ := increment_radius hδ hL hP hp le_rfl hl (Nat.succ_pos k) hsize
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref m k (by omega) hk z hz
  let H' (y : RingIncrements (k+1)) := H y+‖y.val‖
  let G := gibbsWeight (fun _ ↦ q) W H'
  have hH' : Measurable H' := hH.add measurable_subtype_coe.norm
  have hLip' (y v : RingIncrements (k+1)) : H' y-H' v≤(L+1)*∑ j, |y.val j-v.val j| := by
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
  have hUp (y) : ENNReal.ofReal (Real.exp ‖y.val‖)*F y ≤ a * G y := by
    rw [hEq,mul_left_comm a]
    apply mul_le_mul' le_rfl
    unfold F a q ringProfileWeight NHBandPoisson.gibbsWeight
    rw [hmk,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
    ac_rfl
  have hLow (y) (hy : y ∈ incrementCube (k+1) (T*columnEta W)) :
      G y ≤ (ENNReal.ofReal (Real.exp 1)*a)*F y := by
    rw [hEq,mul_assoc]
    have hy₁ : ‖y.val‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b ↦
      (Real.norm_eq_abs _).trans_le ((hy b).trans (hR.le.trans (min_le_right _ _)))
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy₁))
    have hy₀ : y∈incrementCube (k+1) r := fun b ↦ (hy b).trans (hR.le.trans (min_le_left _ _))
    unfold F a q ringProfileWeight NHBandPoisson.gibbsWeight
    rw [hmk,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hGF y hy₀)).trans_eq ?_
    ac_rfl
  have hF := measurable_ringProfileWeight m k z
  have hq : q ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  obtain ⟨hFin,hZ⟩ := cube_normalizer hW hk hδ hδ'.le hq.1 hq.2 hL' hP
    (by linarith only [hGap]) (le_min hρ (hρ.trans (hR.le.trans (min_le_right _ _))))
    hH' hF hLip' hLow
  let R := shareFactor W (tilt i q) u
  have hG : Measurable G := measurable_gibbsWeight _ _ hH'
  have hU : Measurable R := measurable_shareFactor _ (measurable_tilt i q) _
  have hTail : (∫⁻ y in S,R y ∂μ.withDensity G) ≤
      ENNReal.ofReal ((W:ℝ)^(-(A+6*P+1))) * (μ.withDensity G) univ := by
    rcases hCase with rfl|h
    · exact hs i (by omega) hn q hq μ H' hH' hLip' u hu
    · refine (lintegral_mono_set (subset_univ _)).trans ?_
      rw [Measure.restrict_univ]
      exact hLarge i (by omega) hn q hq μ H' hH' hLip' u hu h
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hG hU hS] at hTail
  refine le_trans (b := ∫⁻ y in S,a*(G*R) y ∂μ)
    (lintegral_mono fun y ↦ by rw [Pi.mul_apply,← mul_assoc]; exact mul_le_mul' (hUp y) le_rfl) ?_
  rw [lintegral_const_mul _ (hG.mul hU)]
  refine (mul_le_mul' le_rfl (hTail.trans (mul_le_mul' le_rfl hZ))).trans ?_
  refine le_trans ?_ (mul_le_mul' (prefactor_rate hE hn hP A) le_rfl)
  apply le_of_eq
  dsimp only [a]
  ac_rfl

theorem profile_tail_all {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ A : ℝ, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z∈bulk δ, ∀ i : Fin (k+1), ∀ u ∈ Ioo (0:ℝ) 1,
        (∫⁻ y in bad (k+1) (‖z‖^2) c,
          (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
            shareFactor W (tilt i (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal ((W:ℝ)^(-A)) *
            ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨c,hc,h⟩ := profile_tail_control hδ hδ'
  refine ⟨c,hc,fun A ↦ ?_⟩
  obtain ⟨D,_,hD⟩ := h A
  filter_upwards [hD] with W hW m k hw hk hn z hz i u hu
  exact hW m k hw hk hn z hz i u hu _ (measurableSet_bad ..) (.inl rfl)

theorem profile_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (A : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z∈bulk δ, ∀ i : Fin (k+1), ∀ u ∈ Ioo (0:ℝ) 1,
        (∫⁻ y in bad (k+1) (‖z‖^2) c,
          (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
            shareFactor W (tilt i (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal ((W:ℝ)^(-A)) *
            ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨c,hc,h⟩ := profile_tail_all hδ hδ'
  exact ⟨c,hc,h A⟩

end NHBandPoisson.DirectionRing

