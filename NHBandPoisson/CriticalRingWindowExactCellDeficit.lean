module

public import NHBandPoisson.CriticalRingWindowMassWeightedLogEdge
public import NHBandPoisson.GeometricDeficitTruncatedMoment

/-! The microscopic variance determines the leading bias of finite
geometric interpolation, uniformly in each cell and orientation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

set_option maxHeartbeats 10000000 in
theorem eventually_uniform_ringWindowFiniteCircleMass_cellDeficit_asymptotic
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
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (left : Bool) (j : Fin (k n+1)) (θ : unitInterval),
      let μ := ((ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)).map ringPeriodicPath :
        Measure Profile)
      |((m n+2:ℕ):ℝ)*(1-∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ)-
        ((θ:ℝ)*(1-(θ:ℝ))/2)*nearOriginRingMicroscopicVariance| < ε := by
  let σ := nearOriginRingMicroscopicVariance
  let γ := gaussianReal 0 σ.toNNReal
  have hσ : 0 < σ := nearOriginRingMicroscopicVariance_pos
  have hR₀ := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowPhysicalScaledSqrtEdge_sq_le
    m k hk hK hWidth hA₀ hA zero_le_one hLower hUpper r hr hr' hR₀ U hU hSub hCount
  have hG : Tendsto (fun N : ℕ ↦ ∫ x, truncatedSquare (N:ℝ) x ∂γ) atTop (𝓝 σ) := by
    simpa only [γ,Real.coe_toNNReal _ hσ.le] using tendsto_integral_truncatedSquare_gaussianReal σ.toNNReal
  have hTailLim : Tendsto (fun N : ℕ ↦ Real.sqrt C*Real.sqrt (2*σ/(N:ℝ)^2)) atTop (𝓝 0) := by
    have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hP := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hCast
    have h := (tendsto_inv_atTop_zero.comp hP).const_mul (2*σ)
    rw [mul_zero] at h
    have hS := ((Real.continuous_sqrt.tendsto 0).comp h).const_mul (Real.sqrt C)
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_def,div_eq_mul_inv] using hS
  have hGauss := Metric.tendsto_nhds.mp hG (ε/4) (by positivity)
  have hSmallTail := hTailLim.eventually (Iio_mem_nhds (by positivity : 0 < ε/4))
  obtain ⟨N,hN,hGauss',hTail'⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (hGauss.and hSmallTail)).exists
  let R : ℝ := N
  have hR : 0 < R := Nat.cast_pos.mpr hN
  have hGaussR : |(∫ x, truncatedSquare R x ∂γ)-σ| < ε/4 := by
    simpa only [Real.dist_eq] using hGauss'
  have hTailR : Real.sqrt C*Real.sqrt (2*σ/R^2) < ε/4 := hTail'
  have hWeighted := eventually_abs_integral_ringWindow_massWeightedLogEdge_sub_le
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount
    (C := R^2) (sq_nonneg _) (measurable_truncatedSquare R)
    (fun x ↦ by rw [abs_of_nonneg (truncatedSquare_bounds _ _).1]; exact (truncatedSquare_bounds _ _).2)
    (by positivity : 0 < ε/4)
  have hTV := eventually_uniform_tvDist_ringWindowPhysicalScaledLogEdge_near_origin
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount
    (div_pos hσ (sq_pos_of_pos hR))
  let c (n : ℕ) := Real.sqrt ((m n+2:ℕ):ℝ)
  have hCLim : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hErr : Tendsto (fun n ↦ (3/2)*R^3/c n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hCLim).const_mul ((3/2)*R^3)
  filter_upwards [hMom,hWeighted,hTV,hCount,hCLim.eventually_ge_atTop R,
    hErr.eventually (Iio_mem_nhds (by positivity : 0 < ε/4))] with n hMn hWeight hTvn hCount' hRc hEn left j θ μ
  let W : ℝ := (m n+2:ℕ)
  let L := k n+1
  let P := (ringWindowPhysicalBlockMassProbability (m n+2) L left (U n) : Measure (Fin L → ℝ))
  let X (x : Fin L → ℝ) := x 0
  let Y (x : Fin L → ℝ) := x 1
  let Z := ringScaledLogMassEdge W (0:Fin L)
  let K (x : Fin L → ℝ) := W*(Real.sqrt (Y x)-Real.sqrt (X x))^2
  let D (x : Fin L → ℝ) := W*symmetricGeometricMassDeficit (X x) (Y x) θ
  let a := (θ:ℝ)*(1-(θ:ℝ))/2
  let S : Set ℝ := {z | R < |z|}
  let b := ∫ x, X x*truncatedSquare R (Z x) ∂P
  let g := ∫ x, truncatedSquare R x ∂γ
  have ha₀ : 0 ≤ a := div_nonneg (mul_nonneg θ.2.1 (sub_nonneg.mpr θ.2.2)) (by norm_num)
  have ha₁ : a ≤ 1 := by
    have h := mul_le_mul θ.2.2 (sub_le_self 1 θ.2.1) (sub_nonneg.mpr θ.2.2) zero_le_one
    dsimp [a]
    linarith only [h]
  have hBulk : ∀ z ∈ U n, ‖z‖ ≤ 1 := fun z hz ↦ (hSub n z hz).trans (hr' n)
  have hc : 0 < c n := Real.sqrt_pos.mpr (by positivity)
  have hW : (c n)^2 = W := Real.sq_sqrt (by positivity)
  have hX : Measurable X := measurable_pi_apply _
  have hY : Measurable Y := measurable_pi_apply _
  have hZ : Measurable Z := measurable_ringScaledLogMassEdge _ _
  have hKMeas : Measurable K := (((Real.continuous_sqrt.measurable.comp hY).sub
    (Real.continuous_sqrt.measurable.comp hX)).pow_const 2).const_mul _
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hZE (x : Fin L → ℝ) : Z x = c n*(Real.log (Y x)-Real.log (X x)) := by
    unfold Z ringScaledLogMassEdge
    rw [finRotate_apply_zero]
  have hPosAll : ∀ᵐ x ∂P, ∀ i : Fin L, 0 < x i ∧ x i ≤ (L:ℝ) :=
    ae_ringWindowPhysicalBlockMass_site_pos_le_length (m n) (k n) (hk n) left (hU n) hBulk hCount'
  have hPos : ∀ᵐ x ∂P, 0 < X x ∧ 0 < Y x := hPosAll.mono fun _ h ↦ ⟨(h 0).1,(h 1).1⟩
  have hXM : (∫ x, X x ∂P) = 1 := integral_ringWindowPhysicalBlockMass_site_eq_one
    (m n) (k n) (hk n) left (hU n) hBulk hCount' 0
  have hXI : Integrable X P := by
    apply Integrable.of_bound hX.aestronglyMeasurable (L:ℝ)
    filter_upwards [hPosAll] with x hx
    change ‖x 0‖ ≤ (L:ℝ)
    rw [Real.norm_of_nonneg (hx 0).1.le]
    exact (hx 0).2
  have hKP : MemLp K 2 P := (memLp_two_iff_integrable_sq hKMeas.aestronglyMeasurable).mpr (hMn left).1
  have hKsq : (∫ x, (K x)^2 ∂P) ≤ C := (hMn left).2
  have hT : (P.map Z).real S ≤ 2*σ/R^2 := by
    have h₁ := measureReal_gaussianReal_abs_gt_le_variance_div_sq hR hσ.le
    let _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have h₂ := (abs_le.mp (abs_probReal_sub_le_half_tvDist (P.map Z) γ hS)).2
    have h₃ := hTvn left 0
    change tvDist (P.map Z) γ < σ/R^2 at h₃
    change γ.real S ≤ σ/R^2 at h₁
    rw [mul_div_assoc]
    linarith only [h₁,h₂,h₃,show 0 ≤ σ/R^2 by positivity]
  have hPr : P.real {x | R < |Z x|} ≤ 2*σ/R^2 := by
    change P.real (Z ⁻¹' S) ≤ _
    rw [← map_measureReal_apply hZ hS]
    exact hT
  have hTrunc : |(∫ x, D x ∂P)-a*b| ≤
      (3/2)*R^3/c n+(1/2)*Real.sqrt (∫ x, (K x)^2 ∂P)*Real.sqrt (P.real {x | R < |Z x|}) := by
    have hK' : MemLp (fun x ↦ (c n)^2*(Real.sqrt (Y x)-Real.sqrt (X x))^2) 2 P := by
      rw [hW]
      exact hKP
    have h := abs_integral_scaledGeometricDeficit_sub_truncatedMoment_le P hX hY hPos hXI hXM hc hR.le hRc hK' θ
    simp_rw [hW,← hZE] at h
    exact h
  have hTail : Real.sqrt (∫ x, (K x)^2 ∂P)*Real.sqrt (P.real {x | R < |Z x|}) < ε/4 :=
    (mul_le_mul (Real.sqrt_le_sqrt hKsq) (Real.sqrt_le_sqrt hPr) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_lt hTailR
  have hF : |(∫ x, D x ∂P)-a*b| < ε/2 := by
    have hT₁ := mul_lt_mul_of_pos_left hTail (by norm_num : (0:ℝ)<1/2)
    change (3/2)*R^3/c n < ε/4 at hEn
    linarith only [hTrunc,hT₁,hEn,hε]
  have hWgt : |b-g| ≤ ε/4 := hWeight left
  have hb : |b-σ| < ε/2 := by
    refine (abs_sub_le b g σ).trans_lt ?_
    linarith only [hWgt,hGaussR]
  have hF' : |a*b-a*σ| < ε/2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans_lt hb
  have hFinal : |(∫ x, D x ∂P)-a*σ| < ε := by
    refine (abs_sub_le _ (a*b) _).trans_lt ?_
    linarith only [hF,hF']
  have he : (∫ x, D x ∂P) = W*(1-∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ) := by
    have h := integral_ringWindow_symmetricGeometricMassDeficit_eq_cell
      (m n) (k n) (hk n) left (hU n) hBulk hCount' j θ
    dsimp only [D]
    rw [integral_const_mul]
    exact congrArg (W*·) h
  rw [he] at hFinal
  exact hFinal


theorem tendsto_length_mul_ringWindowCellDeficit_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (j : ∀ n, Fin (k n+1)) (θ : unitInterval) :
    Tendsto (fun n ↦
      let μ := ((ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath :
        Measure Profile)
      ((k n+1:ℕ):ℝ)*(1-∫ f, f ((unitIntervalRingCellTime (j n) θ:ℝ):UnitAddCircle) ∂μ))
      atTop (𝓝 (ρ*(((θ:ℝ)*(1-(θ:ℝ))/2)*nearOriginRingMicroscopicVariance))) := by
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
  let D (n : ℕ) :=
    let μ := ((ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath :
      Measure Profile)
    1-∫ f, f ((unitIntervalRingCellTime (j n) θ:ℝ):UnitAddCircle) ∂μ
  let a := (((θ:ℝ)*(1-(θ:ℝ))/2)*nearOriginRingMicroscopicVariance)
  have h : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)*D n) atTop (𝓝 a) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_uniform_ringWindowFiniteCircleMass_cellDeficit_asymptotic
      m k hk hK hWidth hρ₀ hρ₁ hLo hHi r hr hr' hRadius U hU hSub hCount hε] with n hn
    rw [Real.dist_eq]
    exact hn (left n) (j n) θ
  refine (hRatio.mul h).congr fun n ↦ ?_
  change ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)*(((m n+2:ℕ):ℝ)*D n) = ((k n+1:ℕ):ℝ)*D n
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end NHBandPoisson
