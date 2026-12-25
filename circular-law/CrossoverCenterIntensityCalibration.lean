module

public import ReferenceRingRadialTail
public import NHBandPoisson.CrossoverCenterMomentIdentities
public import NHBandPoisson.CrossoverBulkWindowExponential

/-! The center process has mean count `R²` in a disk of radius `R`. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Function
open scoped ENNReal Topology

namespace NHBandPoisson

theorem crossoverBulkDisk_preimage (l k : ℕ) (a : ℂ) (R : ℝ) :
    let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
    (fun z : ℂ ↦ (s:ℂ)*(z-a)) ⁻¹' closedBall 0 R = crossoverBulkMicroscopicDisk l k a R := by
  intro s
  have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
  ext z
  have hS : R*s⁻¹=R*(Real.sqrt (((l+1:ℕ):ℝ)*(k+1:ℝ)))⁻¹ := by
    dsimp only [s]
    push_cast
    rw [add_comm (k:ℝ)]
  unfold crossoverBulkMicroscopicDisk
  rw [← hS]
  simp only [mem_preimage,mem_closedBall,dist_eq_norm,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hs.le,mul_comm s,← div_eq_mul_inv]
  exact (le_div_iff₀ hs).symm

theorem crossoverCenterDisk_preimage (l k : ℕ) (R : ℝ) :
    let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
    (fun z : ℂ ↦ (s:ℂ)*(z-0)) ⁻¹' closedBall 0 R = closedBall 0 (R*s⁻¹) := by
  intro s
  have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
  ext z
  simp only [mem_preimage,mem_closedBall,sub_zero,dist_zero_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hs.le,mul_comm s,← div_eq_mul_inv]
  exact (le_div_iff₀ hs).symm

set_option maxHeartbeats 6500000 in
theorem tendsto_crossoverBulkExpectedDiskCount
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (1+k n) (l n+1))).real
      (crossoverBulkMicroscopicDisk (l n) (k n) (a n) R)) atTop (𝓝 (R^2)) := by
  let N (n : ℕ) := (l n+1:ℝ)*(1+k n:ℕ)
  let s n := Real.sqrt (N n)
  let η n := (s n)⁻¹
  let D n := crossoverBulkMicroscopicDisk (l n) (k n) (a n) R
  have hD n : D n=closedBall (a n) (R*η n) := by
    unfold D crossoverBulkMicroscopicDisk η s N
    push_cast
    rw [add_comm (k n:ℝ)]
  let F n z := crossoverRankOneSpectralDensity (l n) (k n) z/N n
  have hN (n : ℕ) : 0<N n := by unfold N; positivity
  have hNtop : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n ↦ (k n:ℝ)) _ (tendsto_natCast_atTop_atTop.comp hk)
    intro n
    unfold N
    have hL : 1≤(l n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hW : 0≤((1+k n:ℕ):ℝ) := Nat.cast_nonneg _
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hL hW))
  have hη : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNtop)
  have hSize n : (crossoverRankOneRingSize (l n) (k n):ℝ)=N n := by
    unfold crossoverRankOneRingSize N
    push_cast
    rfl
  have hMoving : TendstoLocallyUniformly (fun n (z : ℂ) ↦ F n (a n+(η n:ℂ)*z))
      (fun _ ↦ Real.pi⁻¹) atTop := by
    apply tendstoLocallyUniformly_of_movingOffset
    intro z u hu
    have hz : Tendsto (fun n ↦ (η n:ℂ)*u n) atTop (𝓝 (0:ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,Function.comp_apply] using
        ((Complex.continuous_ofReal.tendsto (0:ℝ)).comp hη).mul hu
    have haza : Tendsto (fun n ↦ a n+(η n:ℂ)*u n) atTop (𝓝 a₀) := by
      simpa only [add_zero] using ha.add hz
    have h := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen
      (by simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hA) _ a₀ ha₀ haza
    simpa only [hSize,F] using h
  have hUniform (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop,∀ z∈D n,|F n z-Real.pi⁻¹|≤δ := by
    have h := (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hMoving) (closedBall (0:ℂ) R)
        (isCompact_closedBall _ _))) δ hδ
    filter_upwards [h] with n hn z hz
    have hu : (s n:ℂ)*(z-a n)∈closedBall 0 R := by
      have he := crossoverBulkDisk_preimage (l n) (k n) (a n) R
      change (fun w : ℂ ↦ (s n:ℂ)*(w-a n)) ⁻¹' closedBall 0 R=D n at he
      rw [← he] at hz
      exact hz
    have hs : (s n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hN n)).ne'
    have he : a n+(η n:ℂ)*((s n:ℂ)*(z-a n))=z := by
      unfold η
      rw [Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ hs,one_mul]
      abel
    have h := hn ((s n:ℂ)*(z-a n)) hu
    change dist Real.pi⁻¹ (F n (a n+(η n:ℂ)*((s n:ℂ)*(z-a n))))<δ at h
    rw [he,Real.dist_eq,abs_sub_comm] at h
    exact h.le
  have hArea (n : ℕ) : (volume:Measure ℂ).real (D n)=Real.pi*R^2/N n := by
    have hε : 0≤η n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [hD]
    change ((volume:Measure ℂ) (closedBall (a n) (R*η n))).toReal=_
    rw [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg hR.le hε),ENNReal.coe_toReal,NNReal.coe_real_pi,
      mul_pow,show (η n)^2=(N n)⁻¹ by unfold η s; rw [inv_pow,Real.sq_sqrt (hN n).le]]
    ring
  let A n := (expectedSpectrum (matrixLaw (1+k n) (l n+1))).real (D n)
  change Tendsto A atTop (𝓝 (R^2))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(Real.pi*R^2+1)
  have hδ : 0<δ := by unfold δ; positivity
  have hReg : ∀ᶠ n in atTop,schurFlagRegularityMinWidth 1≤1+k n :=
    (hk.eventually_ge_atTop _).mono fun _ h ↦ h.trans (Nat.le_add_left _ _)
  filter_upwards [hReg,hUniform δ hδ] with n hn hBound
  have hCont := continuous_crossoverRankOneSpectralDensity (l n) (k n) (hLen n) hn
  let μ := (volume:Measure ℂ).restrict (D n)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hInt : Integrable (crossoverRankOneSpectralDensity (l n) (k n)) μ :=
    by
      change IntegrableOn _ (D n)
      rw [hD]
      exact hCont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hF : Integrable (F n) μ := hInt.div_const _
  have hVal : A n=∫ z,crossoverRankOneSpectralDensity (l n) (k n) z ∂μ := by
    unfold A
    rw [expectedSpectrum_crossoverRankOne_eq_withDensity _ _ (hLen n) hn,Measure.real,
      withDensity_apply _ (show MeasurableSet (D n) from measurableSet_closedBall),
      ← ofReal_integral_eq_lintegral_ofReal hInt
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hAμ : μ.real univ=Real.pi*R^2/N n := by
    change ((volume:Measure ℂ).restrict (D n)).real univ=_
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,hArea]
  have hConst : (∫ _ : ℂ,Real.pi⁻¹ ∂μ)=R^2/N n := by
    rw [integral_const,smul_eq_mul,hAμ]
    field_simp [Real.pi_pos.ne', (hN n).ne']
  have hDiff : A n-R^2=N n*(∫ z,F n z-Real.pi⁻¹ ∂μ) := by
    rw [hVal,integral_sub hF (integrable_const _),hConst]
    change _=N n*((∫ z,crossoverRankOneSpectralDensity (l n) (k n) z/N n ∂μ)-_)
    rw [integral_div]
    field_simp [(hN n).ne']
  have hNorm : ‖∫ z,F n z-Real.pi⁻¹ ∂μ‖≤δ*μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℂ)) (show MeasurableSet (D n) from measurableSet_closedBall)]
      with z hz
    simpa only [Real.norm_eq_abs] using hBound z hz
  rw [Real.dist_eq,hDiff,abs_mul,abs_of_nonneg (hN n).le]
  have hAlg : N n*(δ*μ.real univ)=δ*(Real.pi*R^2) := by
    rw [hAμ]
    field_simp [(hN n).ne']
  refine (mul_le_mul_of_nonneg_left hNorm (hN n).le).trans_lt ?_
  rw [hAlg]
  unfold δ
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith only [hε]

theorem tendsto_crossoverCenterExpectedDiskCount
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ∫ p : PlanarVagueMeasure,p.measure.real univ
      ∂(crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map
        (fun p ↦ p.restrict (closedBall 0 R))) atTop (𝓝 (R^2)) := by
  have h := tendsto_crossoverBulkExpectedDiskCount hτ hR l k hl hk hLen hA
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds
  refine h.congr fun n ↦ ?_
  rw [integral_crossoverCenterSpectralLaw_restrict_mass _ _ measurableSet_closedBall,
    crossoverBulkDisk_preimage]

theorem exists_crossoverCenterIntensitySchedule {τ : ℝ} (hτ : 0<τ) :
    ∃ l : ℕ→ℕ,Tendsto l atTop atTop ∧ (∀ n,3≤l n+1) ∧
      Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 2+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hLen (n : ℕ) : 3≤l n+1 := by unfold l; omega
  have hInv : Tendsto (fun n : ℕ ↦ (1:ℝ)/((1+n:ℕ):ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (1:ℝ)+(n:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
    refine (tendsto_inv_atTop_zero.comp ht).congr fun n ↦ ?_
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,one_div]
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    have h := hRatio.add hInv
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq,← add_div]
    congr 1
    ring
  exact ⟨l,hl,hLen,hA⟩

set_option maxHeartbeats 8500000 in
theorem IsCrossoverCenterPointProcess.integral_closedBallMass
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) :
    (∫ p : PlanarVagueMeasure,p.measure.real (closedBall (0:ℂ) R) ∂ν)=R^2 := by
  obtain ⟨l,hl,hLen,hA⟩ := exists_crossoverCenterIntensitySchedule hτ
  let f (p : PlanarVagueMeasure) := p.measure.real univ
  have hf : Measurable f := ENNReal.measurable_toReal.comp
    (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ)
  have hF (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)≤1*(p.1:ℝ)^1 := by
    unfold f Measure.real
    rw [FinitePlanarPoisson.measure_configuration,Measure.finsetSum_apply _ _ _]
    simp
  have hMem := (hν.integrable_sq_and_tendsto_integral_window hτ l id hl tendsto_id hA
    (B:=closedBall (0:ℂ) R) measurableSet_closedBall isBounded_closedBall (f:=f)
    hf (fun _ ↦ ENNReal.toReal_nonneg) 1 hF).2
  have h := tendsto_nhds_unique hMem (tendsto_crossoverCenterExpectedDiskCount hτ hR l id hl tendsto_id hLen hA)
  rw [integral_map (PlanarVagueMeasure.measurable_restrict measurableSet_closedBall).aemeasurable
    hf.aestronglyMeasurable] at h
  change (∫ p : PlanarVagueMeasure,(p.measure.restrict (closedBall 0 R)).real univ ∂
    (ν:Measure PlanarVagueMeasure))=R^2 at h
  simpa only [Measure.real,Measure.restrict_apply_univ] using h

theorem crossoverCenterCanonicalFactorialDensity_rankOne {τ : ℝ} (hτ : 0<τ)
    (x : Fin 1→ℂ) :
    crossoverCenterCanonicalFactorialDensity 0 hτ x=Real.pi⁻¹ := by
  obtain ⟨ν,hν,_⟩ := existsUnique_crossoverCenterPointProcess hτ
  let B := closedBall (0:ℂ) 1
  let U (p : PlanarVagueMeasure) := p.restrict B
  let c := crossoverCenterCanonicalFactorialDensity 0 hτ (0:Fin 1→ℂ)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hStat (p : PlanarVagueMeasure) : planarLinearStatistic (fun _ ↦ 1) p=p.measure.real univ := by
    simp [planarLinearStatistic,integral_const]
  have hCenter (y : Fin 1→ℂ) : crossoverCenterCanonicalFactorialDensity 0 hτ y=c := by
    unfold c
    have he : (fun i : Fin 1 ↦ (0:Fin 1→ℂ) i+y 0)=y := by
      funext i
      rw [Pi.zero_apply,zero_add,Subsingleton.elim i (0:Fin 1)]
    have h := crossoverCenterCanonicalFactorialDensity_translate 0 hτ (0:Fin 1→ℂ) (y 0)
    rwa [he] at h
  have h := hν.integral_planarLinearStatistic hτ hB isBounded_closedBall
    (f:=fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp only [hStat,one_mul,hCenter] at h
  let F (p : PlanarVagueMeasure) := p.measure.real univ
  have hF : Measurable F :=
    ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ)
  change (∫ p,F p ∂(ν:Measure PlanarVagueMeasure).map U)=_ at h
  rw [integral_map (PlanarVagueMeasure.measurable_restrict hB).aemeasurable hF.aestronglyMeasurable] at h
  have hSum : (∫ p : PlanarVagueMeasure,(U p).measure.real univ ∂(ν:Measure PlanarVagueMeasure))=1 := by
    change (∫ p : PlanarVagueMeasure,(p.measure.restrict B).real univ ∂(ν:Measure PlanarVagueMeasure))=1
    rw [show (fun p : PlanarVagueMeasure ↦ (p.measure.restrict B).real univ) =
        (fun p ↦ p.measure.real B) from funext fun p ↦ by
      unfold Measure.real
      rw [Measure.restrict_apply_univ]]
    exact (hν.integral_closedBallMass hτ zero_lt_one).trans (by norm_num)
  have hArea : (windowTupleMeasure (volume.restrict B) 1).real univ=Real.pi := by
    unfold windowTupleMeasure Measure.real
    rw [Measure.pi_univ,Fin.prod_univ_one,Measure.restrict_apply_univ]
    simp [B,Complex.volume_closedBall]
  change (∫ p,(U p).measure.real univ ∂(ν:Measure PlanarVagueMeasure))=
    ∫ _ : Fin 1→ℂ,c ∂windowTupleMeasure (volume.restrict B) 1 at h
  rw [hSum,integral_const,smul_eq_mul,hArea] at h
  rw [hCenter]
  rw [← one_div]
  exact (eq_div_iff Real.pi_pos.ne').mpr (by simpa only [mul_comm] using h.symm)

end NHBandPoisson
