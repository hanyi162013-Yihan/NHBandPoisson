module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailSeriesLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergyAtomless
public import NHBandPoisson.UniformRealDistributionConvergence
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaExactTail

/-! The leading small-energy exponential has prefactor
two times the square root of two divided by the square root of pi. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_nhdsGT_of_ae_eq_of_continuousOn {f g : ℝ → ℝ} {K : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (he : f =ᵐ[volume] g)
    (h : Tendsto g (𝓝[>] 0) (𝓝 K)) : Tendsto f (𝓝[>] 0) (𝓝 K) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hG := Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hG
  let U := Ioo (0:ℝ) δ
  let H (x : ℝ) := |f x-K|
  let V := U ∩ H ⁻¹' (Ioi (ε/2))
  have hU : IsOpen U := isOpen_Ioo
  have hH : ContinuousOn H U := ((hf.mono Ioo_subset_Ioi_self).sub continuousOn_const).abs
  have hV : IsOpen V := hH.isOpen_inter_preimage hU isOpen_Ioi
  have hNull : (volume : Measure ℝ) V = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with x hx hxV
    have hgt : ε/2 < H x := hxV.2
    have hlt := hSub hxV.1
    change dist (g x) K < ε/2 at hlt
    rw [Real.dist_eq,← hx] at hlt
    exact hgt.not_ge hlt.le
  have hB (x : ℝ) (hx : x ∈ U) : H x ≤ ε/2 := by
    by_contra! hgt
    exact (hV.measure_pos (volume : Measure ℝ) ⟨x,hx,hgt⟩).ne' hNull
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,fun x hx ↦ ?_⟩
  change dist (f x) K < ε
  rw [Real.dist_eq]
  exact (hB x hx).trans_lt (half_lt_self hε)

namespace PlanarPoissonSample

theorem poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq :
    (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2 = poissonSwitchVarianceRate/8 := by
  unfold poissonSwitchBridgeEnergySmallTailSeriesParameter poissonSwitchBridgeEnergyLaplaceRootScale
  rw [Nat.cast_zero,zero_add,mul_pow,Real.sq_sqrt
    (show 0 ≤ 2*poissonSwitchVarianceRate by positivity [poissonSwitchVarianceRate_pos])]
  ring

theorem continuous_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic :
    Continuous (fun x : ℝ ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)) := by
  let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
  have he : (fun x : ℝ ↦ P.real (Iic x)) = (cdf P : ℝ → ℝ) :=
    funext fun x ↦ (cdf_eq_real P x).symm
  rw [he]
  exact continuous_cdf_of_singletons_null P measure_poissonSwitchBrownianBridgeEnergy_singleton

theorem ae_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_eq_smallTailSeries :
    (fun x ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)) =ᵐ[volume]
      (fun x ↦ (poissonSwitchBridgeEnergySmallTailSeries x).toReal) := by
  let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
  have hAtom (x : ℝ) : P {x} = 0 := measure_poissonSwitchBrownianBridgeEnergy_singleton x
  have hTail (x : ℝ) : P (Iic x) = P (Iio x) := by
    have he : Iic x = Iio x ∪ {x} := by ext y; exact le_iff_lt_or_eq
    have hd : Disjoint (Iio x) ({x} : Set ℝ) := Set.disjoint_left.mpr fun _ hy h ↦ by
      exact (show _ < x from hy).ne (mem_singleton_iff.mp h)
    rw [he,measure_union hd (measurableSet_singleton _),hAtom,add_zero]
  filter_upwards [ae_poissonSwitchBridgeEnergyRawLaw_Iio_eq_smallTailSeries] with x hx
  change (P (Iic x)).toReal = _
  rw [hTail]
  exact congrArg ENNReal.toReal hx

theorem tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic :
    Tendsto (fun x : ℝ ↦ Real.exp (poissonSwitchVarianceRate/(8*x))*
      (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x))
      (𝓝[>] 0) (𝓝 (2*Real.sqrt 2/Real.sqrt Real.pi)) := by
  let P := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
  let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
  let f (x : ℝ) := Real.exp (β/x)*P.real (Iic x)
  let g (x : ℝ) := Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal
  have hβ : β = poissonSwitchVarianceRate/8 := poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq
  have hC : Continuous (fun x : ℝ ↦ P.real (Iic x)) :=
    continuous_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  have hf : ContinuousOn f (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuous_id.continuousOn
      (fun x hx ↦ (show 0 < x from hx).ne'))).mul hC.continuousOn
  have hEq : f =ᵐ[volume] g := ae_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_eq_smallTailSeries.mono
    fun x hx ↦ congrArg (fun y : ℝ ↦ Real.exp (β/x)*y) hx
  have h := tendsto_nhdsGT_of_ae_eq_of_continuousOn hf hEq
    tendsto_exp_mul_poissonSwitchBridgeEnergySmallTailSeries
  refine h.congr fun x ↦ ?_
  unfold f
  rw [hβ,div_div]

theorem measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_eq_raw (x : ℝ) : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x) =
    (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic (x/(4/Real.pi)⁻¹)) := by
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  rw [measureReal_def,toMeasure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_map_raw]
  change (((poissonSwitchBridgeEnergyRawLaw : Measure ℝ).map (fun t ↦ c*t)) (Iic x)).toReal = _
  have hM : Measurable (fun t : ℝ ↦ c*t) := measurable_id.const_mul c
  rw [Measure.map_apply hM measurableSet_Iic,measureReal_def]
  congr 2
  ext t
  change c*t ≤ x ↔ t ≤ x/c
  rw [le_div_iff₀ hc,mul_comm c t]

theorem tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic :
    Tendsto (fun x : ℝ ↦ Real.exp (poissonSwitchVarianceRate/(8*(4/Real.pi)*x))*
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x))
      (𝓝[>] 0) (𝓝 (2*Real.sqrt 2/Real.sqrt Real.pi)) := by
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hT : Tendsto (fun x : ℝ ↦ x/c) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (continuous_id.div_const c).continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [id_eq,zero_div] at h
    have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
      (hPos.mono fun _ hx ↦ div_pos hx hc)
  refine (tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic.comp hT).congr fun x ↦ ?_
  change Real.exp (poissonSwitchVarianceRate/(8*(x/c)))*
      (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic (x/c)) =
    Real.exp (poissonSwitchVarianceRate/(8*(4/Real.pi)*x))*
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)
  rw [measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_eq_raw]
  change _ = Real.exp (poissonSwitchVarianceRate/(8*(4/Real.pi)*x))*
    (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic (x/c))
  have he : poissonSwitchVarianceRate/(8*(x/c)) = poissonSwitchVarianceRate/(8*(4/Real.pi)*x) := by
    unfold c
    rw [div_inv_eq_mul]
    ring
  rw [he]

end PlanarPoissonSample

end NHBandPoisson
