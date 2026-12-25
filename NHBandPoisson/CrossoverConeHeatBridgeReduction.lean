module

public import NHBandPoisson.CrossoverConeHeatOrbitalLaw

/-! Equality with the analytic orbital probability gives the exact return
density at the identity. This needs only localization in the Cholesky chart
and control of the eigenvalues of a matrix close to the identity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => Fin k→ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => crossoverCholeskyEndpointSpace k

private def crossoverConeIdentityDeviation (k : ℕ) (P : M[k]) : ℝ :=
  ‖(WithLp.toLp 2 (ginibreHermitianFrobeniusReadout (P-1)) :
    EuclideanSpace ℝ (GinibreHermitianComponent k))‖

private theorem continuous_crossoverConeIdentityDeviation (k : ℕ) :
    Continuous (crossoverConeIdentityDeviation k) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_ginibreHermitianFrobeniusReadout.comp (continuous_id.sub continuous_const))).norm

private theorem crossoverConeIdentityDeviation_one (k : ℕ) :
    crossoverConeIdentityDeviation k 1=0 := by
  have h : ginibreHermitianFrobeniusReadout (0:M[k])=0 := by
    funext p
    rcases p with p|p
    · rfl
    · rcases p with p|p <;> change Real.sqrt 2 * 0=0 <;> rw [mul_zero]
  unfold crossoverConeIdentityDeviation
  rw [sub_self,h,WithLp.toLp_zero,norm_zero]

private theorem norm_crossoverConeSpectralExp_sub_one_le_deviation (k : ℕ) (p : Y[k]×U[k]) :
    ‖(fun i ↦ Real.exp (p.1 i)-1 : Y[k])‖≤crossoverConeIdentityDeviation k (crossoverConeOrbitalReadout k p) := by
  let a (i : Fin k) := Real.exp (p.1 i)-1
  let R := crossoverConeOrbitalReadout k
  let V := Unitary.conjStarAlgAut ℂ M[k] p.2
  have hB : R p-1=ginibreHermitianOrbitalMatrix a p.2 := by
    change V (Matrix.diagonal (fun i ↦ (Real.exp (p.1 i):ℂ)))-1 =
      V (Matrix.diagonal (fun i ↦ (a i:ℂ)))
    rw [← map_one V,← map_sub]
    congr 1
    rw [← Matrix.diagonal_one]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [a,Complex.ofReal_sub]
    · simp [hij]
  have hD : (crossoverConeIdentityDeviation k (R p))^2=∑ i,(a i)^2 := by
    unfold crossoverConeIdentityDeviation
    exact norm_sq_ginibreHermitianOrbital_frequency _
      (hB.symm ▸ isHermitian_ginibreHermitianOrbitalMatrix a p.2) p.2 a hB
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hI : (a i)^2≤∑ j, (a j)^2 :=
    Finset.single_le_sum (fun j (_ : j∈Finset.univ) ↦ sq_nonneg (a j)) (Finset.mem_univ i)
  change ‖a i‖≤crossoverConeIdentityDeviation k (R p)
  rw [Real.norm_eq_abs]
  have hN : 0≤crossoverConeIdentityDeviation k (R p) := norm_nonneg _
  nlinarith [sq_abs (a i),abs_nonneg (a i)]

private theorem crossoverConeSpectralLog_near_identity (k : ℕ) {A : Set Y[k]} (hA : A∈𝓝 0) :
    ∃ δ > (0:ℝ), ∀ p : Y[k]×U[k],
      crossoverConeIdentityDeviation k (crossoverConeOrbitalReadout k p)<δ → p.1∈A := by
  let L (y : Y[k]) (i : Fin k) := Real.log (1+y i)
  have hL₀ : L 0=0 := by ext i; simp [L]
  have hC : ContinuousAt L 0 := by
    apply continuousAt_pi.mpr
    intro i
    have h : ContinuousAt (fun y : Y[k] ↦ 1+y i) 0 :=
      (continuous_const.add (continuous_apply i)).continuousAt
    have h' : ContinuousAt Real.log ((fun y : Y[k] ↦ 1+y i) 0) :=
      Real.continuousAt_log (by simp)
    exact h'.comp (f:=fun y : Y[k] ↦ 1+y i) h
  rw [← hL₀] at hA
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hC.preimage_mem_nhds hA)
  refine ⟨δ,hδ,?_⟩
  intro p hp
  let a (i : Fin k) := Real.exp (p.1 i)-1
  have ha : a∈Metric.ball (0:Y[k]) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (norm_crossoverConeSpectralExp_sub_one_le_deviation k p) hp
  have hLa : L a=p.1 := by
    ext i
    change Real.log (1+(Real.exp (p.1 i)-1))=p.1 i
    rw [show 1+(Real.exp (p.1 i)-1)=Real.exp (p.1 i) by ring,Real.log_exp]
  exact hLa ▸ hB ha

private theorem le_of_local_lintegral_agreement {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X→ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ A∈𝓝 a, ∀ B∈𝓝 b, ∃ S : Set X, MeasurableSet S ∧ 0<μ S ∧ μ S<⊤ ∧
      (∀ x∈S,F x∈A) ∧ (∀ x∈S,G x∈B) ∧
      (∫⁻ x in S,F x ∂μ)=(∫⁻ x in S,G x ∂μ)) : a≤b := by
  by_contra! hlt
  obtain ⟨c,hbc,hca⟩ := exists_between hlt
  obtain ⟨d,hbd,hdc⟩ := exists_between hbc
  obtain ⟨S,hS,hpos,hfin,hF,hG,hInt⟩ := h (Ioi c) (Ioi_mem_nhds hca) (Iio d) (Iio_mem_nhds hbd)
  have hF' : c*μ S≤∫⁻ x in S,F x ∂μ := by
    rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (hF x hx : c<F x).le
  have hG' : (∫⁻ x in S,G x ∂μ)≤d*μ S := by
    rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (hG x hx : G x<d).le
  have hlt' : d*μ S<c*μ S := by
    rw [mul_comm d,mul_comm c]
    exact ENNReal.mul_lt_mul_right hpos.ne' hfin.ne hdc
  exact hlt'.not_ge (hF'.trans (hInt.symm ▸ hG'))

private theorem eq_of_local_lintegral_agreement {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X→ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ A∈𝓝 a, ∀ B∈𝓝 b, ∃ S : Set X, MeasurableSet S ∧ 0<μ S ∧ μ S<⊤ ∧
      (∀ x∈S,F x∈A) ∧ (∀ x∈S,G x∈B) ∧
      (∫⁻ x in S,F x ∂μ)=(∫⁻ x in S,G x ∂μ)) : a=b := by
  refine le_antisymm (le_of_local_lintegral_agreement h) (le_of_local_lintegral_agreement
    (μ:=μ) (F:=G) (G:=F) (fun A hA B hB ↦ ?_))
  obtain ⟨S,hS,hpos,hfin,hF,hG,hInt⟩ := h B hB A hA
  exact ⟨S,hS,hpos,hfin,hG,hF,hInt.symm⟩

set_option maxHeartbeats 1200000 in
theorem crossoverFreeConeChartDensity_zero_eq_of_terminal_eq_identityHeatOrbitalLaw
    {T : ℝ} (hT : 0<T) (k : ℕ)
    (hLaw :
      (crossoverFreeWeylConePathLaw hT k : Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
        (crossoverConeIdentityHeatOrbitalLaw (k+1) hT : Measure M[k+1])) :
    crossoverFreeConeChartDensity hT k (crossoverCholeskyEndpointZero k)=
      crossoverConeContinuousRadialHeatKernel T (0:Y[k+1]) 0/crossoverConeRadialVolumeScale (k+1) := by
  let r := k+1
  let C := crossoverConeEndpointChart k
  let p₀ := crossoverCholeskyEndpointZero k
  let R := crossoverConeOrbitalReadout r
  let ω := crossoverConeWeylOrbitalMeasure r
  let μ := crossoverCholeskySequentialHaarMeasure k
  let s := crossoverConeRadialVolumeScale r
  let c := ENNReal.ofReal s
  let d := ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1)))
  let K (y : Y[r]) := crossoverConeContinuousRadialHeatKernel T (0:Y[r]) y
  let F (p : Y[r]×U[r]) := ENNReal.ofReal (K p.1)
  let e (p : P[k]) := ENNReal.ofReal (crossoverFreeConeChartDensity hT k p)
  have hs : 0<s := div_pos (by positivity) (ginibreWeylGaussianMass_pos r)
  have hc : 0<c := ENNReal.ofReal_pos.mpr hs
  have hd : 0<d := ENNReal.ofReal_pos.mpr (by positivity)
  have hdfin : d≠⊤ := ENNReal.ofReal_ne_top
  have hC : MeasurableEmbedding C := measurableEmbedding_crossoverConeFromCholeskyEndpoints k
  have hC₁ : C p₀=1 := by
    unfold C p₀ crossoverConeEndpointChart
    simp [crossoverCholeskyStateFromEndpoints_zero,crossoverConeFromCholeskyTerminalState_zero]
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout r).measurable
  have he : Continuous e :=
    ENNReal.continuous_ofReal.comp (continuous_crossoverFreeConeChartDensity hT k)
  let L (y : Y[r]) : Y[r]×Y[r] := (0,y)
  have hL : Continuous L := continuous_const.prodMk continuous_id
  have hK₀ : Continuous K :=
    (continuous_crossoverConeContinuousRadialHeatKernel (k:=r) T).comp (f:=L) hL
  have hK := ENNReal.continuous_ofReal.comp (f:=K) hK₀
  obtain ⟨g,hg,hgC,hActual⟩ := exists_crossoverFreeConeTerminalDensity hT k
  let G (p : Y[r]×U[r]) := c*g (R p)
  have hVolume : crossoverConeInvariantVolume k=c • ω.map R :=
    crossoverConeInvariantVolume_eq_orbitalReadout k
  have hOrbital : (crossoverConeIdentityHeatOrbitalLaw r hT : Measure M[r])=
      (ω.withDensity F).map R := crossoverConeIdentityHeatOrbitalLaw_eq_map_withDensity r hT
  have hI (S : Set M[r]) (hS : MeasurableSet S) :
      (∫⁻ p in R ⁻¹' S,F p ∂ω)=(∫⁻ p in R ⁻¹' S,G p ∂ω) := by
    have h := congrArg (fun m : Measure M[r] ↦ m S) (hOrbital.symm.trans (hLaw.symm.trans hActual))
    rw [hVolume] at h
    change ((ω.withDensity F).map R) S=((c • ω.map R).withDensity g) S at h
    rw [Measure.map_apply hR hS,withDensity_apply _ (hR hS),
      withDensity_smul_measure,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS,
      setLIntegral_map hS hg hR] at h
    change _=∫⁻ p in R ⁻¹' S,c*(g ∘ R) p ∂ω
    rw [lintegral_const_mul c (hg.comp hR)]
    exact h
  have hLim : ENNReal.ofReal (K 0)=c*e p₀ := by
    apply eq_of_local_lintegral_agreement (μ:=ω) (F:=F) (G:=G)
    intro A hA B hB
    obtain ⟨δ,hδ,hSpec⟩ := crossoverConeSpectralLog_near_identity r
      ((hK.continuousAt (x:=(0:Y[r]))).preimage_mem_nhds hA)
    let D (p : P[k]) := crossoverConeIdentityDeviation r (C p)
    have hD : Continuous D := (continuous_crossoverConeIdentityDeviation r).comp
      (continuous_crossoverConeEndpointChart k)
    have hD₀ : D p₀=0 := by
      change crossoverConeIdentityDeviation r (C p₀)=0
      rw [hC₁,crossoverConeIdentityDeviation_one]
    have hNearD : D ⁻¹' Iio δ∈𝓝 p₀ :=
      (hD.continuousAt (x:=p₀)).preimage_mem_nhds (Iio_mem_nhds (hD₀.symm ▸ hδ))
    have hNearG : (fun p ↦ c*e p) ⁻¹' B∈𝓝 p₀ :=
      (((ENNReal.continuous_const_mul (a:=c) ENNReal.ofReal_ne_top).comp (f:=e) he).continuousAt
        (x:=p₀)).preimage_mem_nhds hB
    obtain ⟨V,hpV,hV,hVfin⟩ := μ.exists_isOpen_measure_lt_top p₀
    have hN : V∩(D ⁻¹' Iio δ)∩((fun p ↦ c*e p) ⁻¹' B)∈𝓝 p₀ :=
      inter_mem (inter_mem (hV.mem_nhds hpV) hNearD) hNearG
    obtain ⟨O,hON,hO,hpO⟩ := mem_nhds_iff.mp hN
    let S := C '' O
    let W := R ⁻¹' S
    have hS : MeasurableSet S := hC.measurableSet_image.mpr hO.measurableSet
    have hMeasure : c*ω W = d*μ O := by
      have hLeft := congrArg (fun m : Measure M[r] ↦ m S) hVolume
      change (d • μ.map C) S=(c • ω.map R) S at hLeft
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
        Measure.map_apply hR hS,Measure.map_apply hC.measurable hS] at hLeft
      change d*μ (C ⁻¹' (C '' O))=c*ω W at hLeft
      rw [hC.injective.preimage_image] at hLeft
      exact hLeft.symm
    have hPos : 0<ω W := by
      refine pos_iff_ne_zero.mpr (fun h ↦ ?_)
      have hPos' := ENNReal.mul_pos hd.ne' (hO.measure_pos μ ⟨p₀,hpO⟩).ne'
      rw [← hMeasure,h,mul_zero] at hPos'
      exact lt_irrefl _ hPos'
    have hFin : ω W<⊤ := by
      refine lt_top_iff_ne_top.mpr (fun h ↦ ?_)
      have hFin' := ENNReal.mul_lt_top hdfin.lt_top ((measure_mono
        (show O⊆V from fun q hq ↦ (hON hq).1.1)).trans_lt hVfin)
      rw [← hMeasure,h,ENNReal.mul_top hc.ne'] at hFin'
      exact lt_irrefl _ hFin'
    refine ⟨W,hR hS,hPos,hFin,?_,?_,hI S hS⟩
    · intro p hp
      obtain ⟨q,hq,hqp⟩ := hp
      have hDq := (hON hq).1.2
      change crossoverConeIdentityDeviation r (C q)<δ at hDq
      apply hSpec p
      change crossoverConeIdentityDeviation r (R p)<δ
      rwa [← hqp]
    · intro p hp
      obtain ⟨q,hq,hqp⟩ := hp
      have hGq := (hON hq).2
      have heq : g (C q)=e q := congrFun hgC q
      change c*g (R p)∈B
      rw [← hqp,heq]
      exact hGq
  have hPos : 0≤K 0 := by
    unfold K
    rw [crossoverConeContinuousRadialHeatKernel_zero]
    exact mul_nonneg (div_nonneg (by positivity)
      (mul_nonneg (ginibreWeylGaussianMass_pos r).le (pow_nonneg hT.le _))) (Real.exp_nonneg _)
  have he₀ := (crossoverFreeConeChartDensity_pos hT k p₀).le
  have hReal := congrArg ENNReal.toReal hLim
  change (ENNReal.ofReal (K 0)).toReal=
    (ENNReal.ofReal s*ENNReal.ofReal (crossoverFreeConeChartDensity hT k p₀)).toReal at hReal
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hPos,ENNReal.toReal_ofReal hs.le,ENNReal.toReal_ofReal he₀] at hReal
  exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans hReal.symm)

theorem crossoverWeightedCholeskyState_mass_one_of_terminal_eq_identityHeatOrbitalLaw
    {T : ℝ} (hT : 0<T) (k : ℕ)
    (hLaw :
      (crossoverFreeWeylConePathLaw hT k : Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
        (crossoverConeIdentityHeatOrbitalLaw (k+1) hT : Measure M[k+1])) :
    crossoverWeightedCholeskyState hT k Set.univ=1 :=
  (crossoverWeightedCholeskyState_mass_one_iff_free_cone_terminal_density_at_identity hT k).mpr
    (crossoverFreeConeChartDensity_zero_eq_of_terminal_eq_identityHeatOrbitalLaw hT k hLaw)

end NHBandPoisson
