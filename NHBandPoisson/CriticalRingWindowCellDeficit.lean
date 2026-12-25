module

public import NHBandPoisson.CriticalRingFiniteSquareRootMassIncrement
public import NHBandPoisson.RingWindowCellDeficit
public import NHBandPoisson.SquareRootMassIncrementLower

/-! In critical near-origin windows, the expected geometric interpolation
deficit is of order the inverse number of blocks at every fixed interior
cell time. The estimates are uniform over the cells and both orientations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

set_option maxHeartbeats 8500000 in
theorem exists_eventually_ringWindowFiniteCircleMass_cellDeficit_bounds_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      ∀ (j : Fin (k n+1)) (θ : unitInterval),
        let μ := ((ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)).map ringPeriodicPath :
          Measure Profile)
        let D := 1-(∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ)
        c*((θ:ℝ)*(1-(θ:ℝ)))/((k n+1:ℕ):ℝ) ≤ D ∧ D ≤ C/((k n+1:ℕ):ℝ) := by
  have hLo := (hRatio.eventually (Ioi_mem_nhds (by linarith only [hρ] : ρ/2 < ρ))).mono fun _ h ↦ h.le
  have hHi := (hRatio.eventually (Iio_mem_nhds (by linarith : ρ < ρ+1))).mono fun _ h ↦ h.le
  have hρ₀ : 0 < ρ/2 := by positivity
  have hρ₁ : 0 < ρ+1 := by positivity
  have hK : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hLo,hWidth.eventually_ge_atTop (((b+1:ℕ):ℝ)/(ρ/2))] with n hn hW
    have hW₀ : 0 < ((m n+2:ℕ):ℝ) := by positivity
    have hB : ((b+1:ℕ):ℝ) ≤ ((k n+1:ℕ):ℝ) :=
      ((div_le_iff₀ hρ₀).mp hW).trans (by rw [mul_comm]; exact (le_div_iff₀ hW₀).mp hn)
    exact Nat.le_of_succ_le_succ (by exact_mod_cast hB)
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨b,hb,hLow⟩ := exists_eventually_integral_physicalRingMassIncrementSq_ge
    m k hk hWidth hρ₀ hρ₁ hLo hHi r hr hr' hRadius U hU hSub hCount
  obtain ⟨A,hA,hFourth⟩ := exists_eventually_integral_abs_physicalRingMassIncrement_pow_le
    m k hk hK hWidth hρ₁ zero_le_one hHi r hr hr' hR U hU hSub hCount 4 (by decide)
  obtain ⟨M,hM,hNorm⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hρ₁ zero_le_one hHi r hr hr' hR U hU hSub hCount 2 0 0
  obtain ⟨K,hK₀,hUpper⟩ := exists_eventually_integral_ringAdjacentSqrtMassSq_window_le
    m k hk hK hWidth hρ₁ zero_le_one hHi r hr hr' hR U hU hSub hCount
  let B := 2*Real.sqrt A*Real.sqrt (36*M)
  have hB : 0 < B := by unfold B; positivity
  let δ := b/B
  have hδ : 0 < δ := div_pos hb hB
  refine ⟨b^2/B,by positivity,K/2,by positivity,?_⟩
  filter_upwards [hLow,hFourth,hNorm,hUpper,hCount] with n hLow' hFourth' hNorm' hUpper' hCount' left j θ μ D
  let L := k n+1
  let W := m n+2
  let μ₀ := (ringWindowScaledMassProbability (W := W) (k n) left (U n) : Measure C(unitInterval, ℝ))
  let ν := (ringWindowPhysicalBlockMassProbability W L left (U n) : Measure (Fin L → ℝ))
  let X (f : Profile) := f (blockCoordinate j:UnitAddCircle)
  let Y (f : Profile) := f (blockCoordinate (j+1):UnitAddCircle)
  let S (f : Profile) := (X f+Y f)^2
  let R (f : Profile) := (Real.sqrt (Y f)-Real.sqrt (X f))^2
  let s := quadraticRingSiteTime (1:Fin L)
  let t := quadraticRingSiteTime (0:Fin L)
  let V (x : Fin L → ℝ) := (Real.sqrt (x 1)-Real.sqrt (x 0))^2
  have hL : 4 ≤ L := hk n
  have hL₀ : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hL₂ : 2 ≤ L := (by decide : 2 ≤ 4).trans hL
  have hBulk : ∀ z ∈ U n, ‖z‖ ≤ 1 := fun z hz ↦ (hSub n z hz).trans (hr' n)
  have hX : Continuous X := continuous_eval_const _
  have hY : Continuous Y := continuous_eval_const _
  have hS : Continuous S := (hX.add hY).fun_pow _
  have hRc : Continuous R := ((Real.continuous_sqrt.comp hY).sub (Real.continuous_sqrt.comp hX)).fun_pow _
  have hPos (i : Fin L) : ∀ᵐ f ∂μ, 0 < f (blockCoordinate i:UnitAddCircle) :=
    ae_ringWindowFiniteCircleMass_site_pos (W := W) (k n) left (U n) i
  have hBound (i : Fin L) : ∀ᵐ f ∂μ, 0 < f (blockCoordinate i:UnitAddCircle) ∧
      f (blockCoordinate i:UnitAddCircle) ≤ (L:ℝ) := by
    filter_upwards [ae_all_iff.mpr hPos,
      ae_ringWindowFiniteCircleMass_sum_eq_length (W := W) (k n) left (U n)] with f hp hs
    refine ⟨hp i,?_⟩
    rw [← hs]
    exact Finset.single_le_sum (f := fun a : Fin L ↦ f (blockCoordinate a:UnitAddCircle))
      (fun a _ ↦ (hp a).le) (Finset.mem_univ _)
  have hRI : Integrable R μ := by
    apply Integrable.of_bound hRc.aestronglyMeasurable (2*(L:ℝ))
    filter_upwards [hBound j,hBound (j+1)] with f hx hy
    change ‖R f‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ R f from sq_nonneg _)]
    have hProd := mul_nonneg (Real.sqrt_nonneg (X f)) (Real.sqrt_nonneg (Y f))
    dsimp only [R]
    change 0 < X f ∧ X f ≤ (L:ℝ) at hx
    change 0 < Y f ∧ Y f ≤ (L:ℝ) at hy
    nlinarith only [hx.2,hy.2,Real.sq_sqrt hx.1.le,Real.sq_sqrt hy.1.le,hProd]
  have h4I : Integrable (fun f ↦ (Y f-X f)^4) μ := by
    apply Integrable.of_bound ((hY.sub hX).fun_pow 4).aestronglyMeasurable ((2*(L:ℝ))^4)
    filter_upwards [hBound j,hBound (j+1)] with f hx hy
    change 0 < X f ∧ X f ≤ (L:ℝ) at hx
    change 0 < Y f ∧ Y f ≤ (L:ℝ) at hy
    change ‖(Y f-X f)^4‖ ≤ _
    have hAbs : |Y f-X f|^4 = (Y f-X f)^4 := by
      rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (Y f-X f)^4)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Y f-X f)^4),← hAbs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (by rw [abs_of_pos hx.1,abs_of_pos hy.1]; linarith only [hx.2,hy.2])) 4
  have hM' : Integrable (fun f : C(unitInterval, ℝ) ↦ ‖f‖^2) μ₀ ∧
      (∫ f, ‖f‖^2 ∂μ₀) ≤ M := by
    have hF : ringBlockMassJointMomentReadout L 2 0 0 = fun f : C(unitInterval, ℝ) ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    have h := hNorm' left
    change Integrable (ringBlockMassJointMomentReadout L 2 0 0) μ₀ ∧
      (∫ f, ringBlockMassJointMomentReadout L 2 0 0 f ∂μ₀) ≤ M at h
    rw [hF] at h
    exact h
  have hSNorm (f : C(unitInterval, ℝ)) : S (ringPeriodicPath f) ≤ 36*‖f‖^2 := by
    let g := ringPeriodicPath f
    have hB₁ : |X g+Y g| ≤ 6*‖f‖ := by
      have hX₁ : |X g| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm _
      have hY₁ : |Y g| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm _
      exact (abs_add_le _ _).trans ((add_le_add hX₁ hY₁).trans
        (by have h := norm_ringPeriodicPath_le f; change ‖g‖ ≤ _ at h; linarith only [h]))
    have h := pow_le_pow_left₀ (abs_nonneg _) hB₁ 2
    change (X g+Y g)^2 ≤ _
    rw [sq_abs,mul_pow] at h
    norm_num at h
    exact h
  have hPer := continuous_ringPeriodicPath.measurable
  have hSI : Integrable S μ := by
    apply (integrable_map_measure hS.aestronglyMeasurable hPer.aemeasurable).mpr
    apply (hM'.1.const_mul 36).mono' (hS.measurable.comp hPer).aestronglyMeasurable
    exact ae_of_all _ fun f ↦ by
      change ‖S (ringPeriodicPath f)‖ ≤ 36*‖f‖^2
      rw [Real.norm_of_nonneg (show 0 ≤ S (ringPeriodicPath f) from sq_nonneg _)]
      exact hSNorm f
  have hSB : (∫ f, S f ∂μ) ≤ 36*M := by
    change (∫ f, S f ∂μ₀.map ringPeriodicPath) ≤ _
    rw [integral_map hPer.aemeasurable hS.aestronglyMeasurable]
    refine (integral_mono ((integrable_map_measure hS.aestronglyMeasurable hPer.aemeasurable).mp hSI)
      (hM'.1.const_mul 36) hSNorm).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM'.2 (by norm_num)
  have hOne : 0 < (1:Fin L).val := by simp [Nat.mod_eq_of_lt (show 1 < L by omega)]
  have hHalf : blockCoordinate (1:Fin L) ≤ 1/2 := by
    rw [blockCoordinate_one_eq_inv hL₂]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ L from hL₂))
  have hSq : b/(L:ℝ) ≤ ∫ f, (Y f-X f)^2 ∂μ := by
    rw [integral_ringWindowFiniteCircleMass_adjacentSq_eq_physical (m n) (k n) hL left (hU n) hBulk hCount' j]
    have h := hLow' left (1:Fin L) hOne hHalf
    rw [blockCoordinate_one_eq_inv hL₂,one_div,← div_eq_mul_inv] at h
    exact h
  have hDist : dist s t = (L:ℝ)⁻¹ := dist_quadraticRingSiteTime_one_zero hL₂
  have h4B : (∫ f, (Y f-X f)^4 ∂μ) ≤ A*((L:ℝ)⁻¹)^2 := by
    have hPair := integral_ringWindowFiniteCircleMass_adjacentPair_eq_physical
      (m n) (k n) hL left (hU n) hBulk hCount' j (G := fun x : ℝ × ℝ ↦ (x.2-x.1)^4)
      ((continuous_snd.sub continuous_fst).fun_pow 4).measurable
    change (∫ f, (Y f-X f)^4 ∂μ) = ∫ x, (x 1-x 0)^4 ∂ν at hPair
    rw [hPair]
    have h := hFourth' (1:Fin L) (0:Fin L) left
    change (∫ x, |x 1-x 0|^4 ∂ν) ≤ A*(Real.sqrt (dist s t))^4 at h
    rw [← show (2*2:ℕ) = 4 by decide,pow_mul,Real.sq_sqrt (dist_nonneg : 0 ≤ dist s t),hDist] at h
    have hAbs (x : Fin L → ℝ) : |x 1-x 0|^4 = (x 1-x 0)^4 := by
      rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (x 1-x 0)^4)]
    simpa only [hAbs] using h
  have hRootLower : (b^2/B)/(L:ℝ) ≤ ∫ f, R f ∂μ := by
    have hPos' : ∀ᵐ f ∂μ, 0 ≤ X f ∧ 0 ≤ Y f := by
      filter_upwards [hPos j,hPos (j+1)] with f hx hy
      exact ⟨hx.le,hy.le⟩
    have h := two_mul_integral_sub_sq_le_sqrt_sub_sq hX.measurable hY.measurable
      hPos' h4I hSI hRI δ
    have hAux : Real.sqrt (∫ f, (Y f-X f)^4 ∂μ) * Real.sqrt (∫ f, S f ∂μ) ≤
        (Real.sqrt A*(L:ℝ)⁻¹)*Real.sqrt (36*M) := by
      have hA' := Real.sqrt_le_sqrt h4B
      rw [Real.sqrt_mul hA.le,Real.sqrt_sq (inv_nonneg.mpr hL₀.le)] at hA'
      exact mul_le_mul hA' (Real.sqrt_le_sqrt hSB) (Real.sqrt_nonneg _) (by positivity)
    have hE : 2*δ*(b/(L:ℝ)) ≤
        (∫ f, R f ∂μ)+δ^2*(B/(L:ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 2*δ)).trans (h.trans ?_)
      apply add_le_add le_rfl
      have hP := mul_le_mul_of_nonneg_left hAux (by positivity : 0 ≤ 2*δ^2)
      unfold B
      rw [div_eq_mul_inv]
      nlinarith only [hP]
    have hAlg : 2*δ*(b/(L:ℝ))-δ^2*(B/(L:ℝ)) = (b^2/B)/(L:ℝ) := by
      unfold δ
      field_simp [hL₀.ne',hB.ne']
      ring
    rw [← hAlg]
    linarith only [hE]
  have hRootUpper : (∫ f, R f ∂μ) ≤ K/(L:ℝ) := by
    have hPair := integral_ringWindowFiniteCircleMass_adjacentPair_eq_physical
      (m n) (k n) hL left (hU n) hBulk hCount' j
      (G := fun x : ℝ × ℝ ↦ (Real.sqrt x.2-Real.sqrt x.1)^2)
      (((Real.continuous_sqrt.comp continuous_snd).sub
        (Real.continuous_sqrt.comp continuous_fst)).fun_pow 2).measurable
    change (∫ f, R f ∂μ) = ∫ x, V x ∂ν at hPair
    let J (f : C(unitInterval, ℝ)) (i : Fin L) := f (quadraticRingSiteTime i)
    have hJ : Measurable J := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
    have hV : Continuous V := ((Real.continuous_sqrt.comp (continuous_apply _)).sub
      (Real.continuous_sqrt.comp (continuous_apply _))).fun_pow _
    have hMap : μ₀.map J = ν := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) hL left (hU n) hBulk hCount')
    rw [hPair,← hMap,integral_map hJ.aemeasurable hV.aestronglyMeasurable]
    apply (le_div_iff₀ hL₀).mpr
    rw [mul_comm,← integral_const_mul]
    exact (hUpper' left).2
  have hCell := ringWindowFiniteCircleMass_cellDeficit_bounds (m n) (k n) hL left (hU n) hBulk hCount' j θ
  have hWeight : 0 ≤ (θ:ℝ)*(1-(θ:ℝ)) := mul_nonneg θ.2.1 (sub_nonneg.mpr θ.2.2)
  change (θ:ℝ)*(1-(θ:ℝ))*(∫ f, R f ∂μ) ≤ D ∧ D ≤ (∫ f, R f ∂μ)/2 at hCell
  constructor
  · refine le_trans ?_ hCell.1
    convert mul_le_mul_of_nonneg_left hRootLower hWeight using 1
    ring
  · refine hCell.2.trans ?_
    exact (div_le_div_of_nonneg_right hRootUpper (by norm_num)).trans_eq (by ring)

end NHBandPoisson
