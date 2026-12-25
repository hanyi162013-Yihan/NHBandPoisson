module

public import NHBandPoisson.CenteredBridgeEnergyConvolution
public import NHBandPoisson.SubcriticalRingMassSecondOrderLimit
public import NHBandPoisson.UniformRealDistributionConvergence

/-! Joint participation and entropy threshold probabilities converge uniformly
to the distribution function of the common bridge energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem tendstoUniformly_jointCDF_halvedDiagonal {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (ℝ × ℝ)} {Q : ProbabilityMeasure ℝ}
    (hWeak : Tendsto P l (𝓝 (Q.map (fun x : ℝ ↦ (x,x/2)))))
    (hNull : ∀ t, (Q : Measure ℝ) {t} = 0) :
    TendstoUniformly (fun n (z : ℝ × ℝ) ↦
      (P n : Measure (ℝ × ℝ)).real {p | p.1 ≤ z.1 ∧ p.2 ≤ z.2})
      (fun z ↦ cdf (Q : Measure ℝ) (min z.1 (2*z.2))) l := by
  let D (x : ℝ) := (x,x/2)
  have hD : Continuous D := continuous_id.prodMk (continuous_id.div_const _)
  have hReduce (L : ℝ × ℝ → ℝ) (hL : Continuous L) (hId : ∀ x, L (D x) = x) :
      TendstoUniformly (fun n t ↦ (P n : Measure (ℝ × ℝ)).real (L ⁻¹' Iic t))
        (cdf (Q : Measure ℝ)) l := by
    have h := (ProbabilityMeasure.continuous_map hL).continuousAt.tendsto.comp hWeak
    have hEq : (Q.map D).map L = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hL.measurable hD.measurable,
        show L ∘ D = id from funext hId,Measure.map_id]
    change Tendsto (fun n ↦ (P n).map L) l (𝓝 ((Q.map D).map L)) at h
    rw [hEq] at h
    have hCDF (n : ι) (t : ℝ) :
        cdf ((P n).map L : Measure ℝ) t = (P n : Measure (ℝ × ℝ)).real (L ⁻¹' Iic t) := by
      rw [cdf_eq_real,measureReal_def,ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hL.measurable measurableSet_Iic]
      rfl
    simpa only [hCDF] using tendstoUniformly_cdf_of_tendsto_of_singletons_null h hNull
  let A (p : ℝ × ℝ) := p.1
  let B (p : ℝ × ℝ) := 2*p.2
  let M (p : ℝ × ℝ) := max (A p) (B p)
  have hA : Continuous A := continuous_fst
  have hB : Continuous B := continuous_snd.const_mul _
  have hM : Continuous M := hA.max hB
  have hDA (x : ℝ) : A (D x) = x := rfl
  have hDB (x : ℝ) : B (D x) = x := by dsimp [B,D]; ring
  have hDM (x : ℝ) : M (D x) = x := by simp only [M,hDA,hDB,max_self]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (hReduce A hA hDA) ε hε,
    Metric.tendstoUniformly_iff.mp (hReduce B hB hDB) ε hε,
    Metric.tendstoUniformly_iff.mp (hReduce M hM hDM) ε hε] with n ha hb hm z
  let μ := (P n : Measure (ℝ × ℝ))
  let t := min z.1 (2*z.2)
  let U : Set (ℝ × ℝ) := {p | p.1 ≤ z.1 ∧ p.2 ≤ z.2}
  have hLower : μ.real (M ⁻¹' Iic t) ≤ μ.real U := by
    apply measureReal_mono (h₂ := measure_ne_top μ _)
    intro p hp
    change max p.1 (2*p.2) ≤ t at hp
    have h₁ := (le_max_left p.1 (2*p.2)).trans (hp.trans (min_le_left _ _))
    have h₂ := (le_max_right p.1 (2*p.2)).trans (hp.trans (min_le_right _ _))
    exact ⟨h₁,by linarith⟩
  have hUpper : μ.real U ≤ max (μ.real (A ⁻¹' Iic t)) (μ.real (B ⁻¹' Iic t)) := by
    rcases le_total z.1 (2*z.2) with hz | hz
    · apply le_trans _ (le_max_left _ _)
      apply measureReal_mono (h₂ := measure_ne_top μ _)
      intro p hp
      change p.1 ≤ t
      rw [show t = z.1 from min_eq_left hz]
      exact hp.1
    · apply le_trans _ (le_max_right _ _)
      apply measureReal_mono (h₂ := measure_ne_top μ _)
      intro p hp
      change 2*p.2 ≤ t
      rw [show t = 2*z.2 from min_eq_right hz]
      exact mul_le_mul_of_nonneg_left hp.2 (by norm_num)
  have ha' := ha t
  have hb' := hb t
  have hm' := hm t
  rw [dist_comm,Real.dist_eq,abs_lt] at ha' hb' hm'
  have hu : max (μ.real (A ⁻¹' Iic t)) (μ.real (B ⁻¹' Iic t)) <
      cdf (Q : Measure ℝ) t + ε := max_lt (by linarith [ha'.2]) (by linarith [hb'.2])
  change dist (cdf (Q : Measure ℝ) t) (μ.real U) < ε
  rw [dist_comm,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hm'.1],by linarith [hUpper.trans_lt hu]⟩

theorem tendstoUniformly_ringBlockMassSecondOrderCDF_of_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (ℝ × ℝ)}
    (hWeak : Tendsto P l
      (𝓝 ((quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one).map unitIntervalMassSecondOrderReadout))) :
    TendstoUniformly (fun n (z : ℝ × ℝ) ↦
      (P n : Measure (ℝ × ℝ)).real {p | p.1 ≤ z.1 ∧ p.2 ≤ z.2})
      (fun z ↦ cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
        (min z.1 (2*z.2))) l := by
  let R := quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one
  let D (x : ℝ) := (x,x/2)
  have hD : Continuous D := continuous_id.prodMk (continuous_id.div_const _)
  have hEq : R.map unitIntervalMassSecondOrderReadout =
      (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one).map D := by
    apply ProbabilityMeasure.toMeasure_injective
    change (R : Measure C(unitInterval, ℝ)).map unitIntervalMassSecondOrderReadout =
      ((R : Measure C(unitInterval, ℝ)).map unitIntervalPathEnergy).map D
    rw [Measure.map_map hD.measurable continuous_unitIntervalPathEnergy.measurable]
    congr 1
    funext f
    simp only [D,Function.comp_apply,unitIntervalMassSecondOrderReadout,
      unitIntervalPathMean_sq_eq_unitIntervalPathEnergy]
  rw [hEq] at hWeak
  exact tendstoUniformly_jointCDF_halvedDiagonal hWeak
    (measure_quadraticRingCenteredBridgeEnergyLaw_singleton le_rfl zero_lt_one)

theorem tendstoUniformly_rightEigenline_blockMassSecondOrderCDF_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    TendstoUniformly (fun n (t : ℝ × ℝ) ↦
      ((((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
        (ringBlockMassSecondOrderObservation (k n) ((m n + 2 : ℕ) : ℝ))) : Measure (ℝ × ℝ)).real
        {p | p.1 ≤ t.1 ∧ p.2 ≤ t.2}))
      (fun t ↦ cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
        (min t.1 (2*t.2))) atTop :=
  tendstoUniformly_ringBlockMassSecondOrderCDF_of_tendsto
    (tendsto_rightEigenline_blockMassSecondOrderLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)

theorem tendstoUniformly_leftEigenline_blockMassSecondOrderCDF_of_sublinearWidth
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0)) :
    TendstoUniformly (fun n (t : ℝ × ℝ) ↦
      ((((leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
        (ringBlockMassSecondOrderObservation (k n) ((m n + 2 : ℕ) : ℝ))) : Measure (ℝ × ℝ)).real
        {p | p.1 ≤ t.1 ∧ p.2 ≤ t.2}))
      (fun t ↦ cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)
        (min t.1 (2*t.2))) atTop :=
  tendstoUniformly_ringBlockMassSecondOrderCDF_of_tendsto
    (tendsto_leftEigenline_blockMassSecondOrderLaw_of_sublinearWidth m k z hk hK hz hWidth hScale hEnergy)

end NHBandPoisson
