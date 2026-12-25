module

public import CrossoverArcWindowMassLimit
public import NHBandPoisson.CrossoverArcLogarithmicPairs
public import NHBandPoisson.CrossoverArcShortArcSinh

/-! The large-radius Jensen estimate for the actual pencil gives the
logarithmic pair input to one-disk spectral averaging. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {l : ℕ}

private def crossoverArcIntervalWeightedCompanionMoment (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) (ψ : ℂ→ℝ≥0∞) : ℝ≥0∞ :=
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  ∫⁻ X : BandMatrix (1+k) (l+1),
    ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w (crossoverArcIntervalPinGauge d a) ψ (X,z)
    ∂matrixLaw (1+k) (l+1)

private theorem crossoverArcIntervalWeightedCompanionMoment_le_density
    (k : ℕ) (w : ℂ) (d : unitInterval) (a : Fin (l+1)→ℂ) (ψ : ℂ→ℝ≥0∞)
    (hψ : Measurable ψ) (hψ₀ : ∀ z,ψ z≠⊤) :
    crossoverArcIntervalWeightedCompanionMoment k w d a ψ≤
      ∫⁻ z,ψ z*crossoverArcIntervalPinDensity k z w d a := by
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  exact lintegral_crossoverRingArcGaugedCompanion_le_density h (Nat.add_comm 1 m)
    (crossoverArcDiscreteInterval l d) a hε w (crossoverArcIntervalPinGauge d a)
    (measurable_crossoverArcIntervalPinGauge d a) ψ hψ hψ₀

theorem crossoverArcIntervalWeightedRootMeasure_mass
    (k : ℕ) (d : unitInterval) (a : Fin (l+1)→ℂ) (ψ : ℂ→ℝ≥0∞)
    (hψ : Measurable ψ) (hψ₀ : ∀ z,ψ z≠⊤) :
    crossoverRingArcWeightedRootMeasure (W:=1+k) (crossoverArcDiscreteInterval l d) a
        (crossoverArcIntervalMicroscopicScale l k : ℂ) ψ univ=
      ∫⁻ z,ψ z*crossoverArcIntervalPinDensity k z 0 d a := by
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  let b := crossoverArcIntervalPinGauge d a
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  rw [← lintegral_one,lintegral_crossoverRingArcWeightedRootMeasure _ _ _ _ hψ _ measurable_const]
  refine (lintegral_congr fun X ↦ tsum_congr fun z ↦ ?_).trans
    (lintegral_crossoverRingArcGaugedCompanion_zero_eq_density h (Nat.add_comm 1 m) A a hε b
      (measurable_crossoverArcIntervalPinGauge d a) ψ hψ hψ₀)
  have hQ := eval_zero_crossoverArcPinnedCompanionPolynomial _ _ z.property.2
  simp [crossoverRingArcGaugedCompanionMark,A,ε,hQ]

private theorem eventually_crossoverArcIntervalWeightedCompanionMoment_le_sphere
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) {r B R : ℝ} (hr : 0<r) (hB : 0≤B) (hR : 0≤R) {C : ℝ≥0∞}
    (hC : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (r^2)/Real.pi)<C)
    (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) (hψ₀ : ∀ z,ψ z≠⊤) (hRad : ∀ z,‖z‖>R→ψ z=0) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      ∀ w∈sphere (0:ℂ) r,crossoverArcIntervalWeightedCompanionMoment (k n) w d a ψ≤C*(∫⁻ z,ψ z) := by
  let w₀ : ℂ := r
  have hn₀ : ‖w₀‖=r := by simp [w₀,abs_of_pos hr]
  have hC₀ : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (‖w₀‖^2)/Real.pi)<C := by simpa only [hn₀] using hC
  filter_upwards [eventually_crossoverArcIntervalPinDensity_le_uniform_profiles
    hτ l k hl hk hLen hRatio w₀ d hB hR hC₀] with n hn
  intro a ha w hw
  have hnw : ‖w‖=r := by simpa only [mem_sphere,dist_zero_right] using hw
  let c := w₀/w
  have hc : ‖c‖=1 := by rw [norm_div,hn₀,hnw,div_self hr.ne']
  have hc' : ‖c‖₊=1 := NNReal.eq hc
  have hc₀ : c≠0 := by rw [← norm_ne_zero_iff,hc]; norm_num
  have hw₁ : w≠0 := by rw [← norm_ne_zero_iff,hnw]; exact hr.ne'
  have hcw : c*w=w₀ := div_mul_cancel₀ _ hw₁
  let a' (i : Fin (l n+1)) := c*a i
  let ψ' (z : ℂ) := ψ (c⁻¹*z)
  have hGa : (fun z : ℂ ↦ c*crossoverArcIntervalPinGauge d a (c⁻¹*z))=
      crossoverArcIntervalPinGauge d a' := by
    funext z
    rw [← crossoverArcIntervalPinGauge_mul,← mul_assoc,mul_inv_cancel₀ hc₀,one_mul]
  have hRot := lintegral_crossoverRingArcGaugedCompanion_rotate (W:=1+k n)
    (crossoverArcDiscreteInterval (l n) d) a (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) w hc'
    (crossoverArcIntervalPinGauge d a) (measurable_crossoverArcIntervalPinGauge d a) ψ hψ
  dsimp only at hRot
  rw [hGa,hcw] at hRot
  change crossoverArcIntervalWeightedCompanionMoment (k n) w₀ d a' ψ' =
    crossoverArcIntervalWeightedCompanionMoment (k n) w d a ψ at hRot
  have hψ' : Measurable ψ' := hψ.comp (measurable_id.const_mul _)
  have hV : (∫⁻ z,ψ' z) = ∫⁻ z,ψ z := by
    rw [lintegral_complex_mul_left_scaling c hc₀ ψ',hc,one_pow,ENNReal.ofReal_one,one_mul]
    apply lintegral_congr
    intro z
    simp only [ψ',← mul_assoc,inv_mul_cancel₀ hc₀,one_mul]
  rw [← hRot,← hV]
  refine (crossoverArcIntervalWeightedCompanionMoment_le_density _ _ _ _ _ hψ'
    (fun z ↦ hψ₀ (c⁻¹*z))).trans ?_
  rw [← lintegral_const_mul _ hψ']
  apply lintegral_mono
  intro z
  change ψ' z*crossoverArcIntervalPinDensity (k n) z w₀ d a'≤C*ψ' z
  rw [mul_comm C]
  by_cases hz : ‖z‖≤R
  · exact mul_le_mul' le_rfl (hn a' (fun i ↦ by simpa only [a',norm_mul,hc,one_mul] using ha i) z hz)
  · have hz' : ‖c⁻¹*z‖>R := by simpa only [norm_mul,norm_inv,hc,inv_one,one_mul] using lt_of_not_ge hz
    simp only [ψ',hRad _ hz',zero_mul,le_refl]

/-- The first root may be tested against any bounded-support weight. The
leading logarithmic count is proportional to the area integral of that
weight, with the linear-in-radius error from the alternating series. -/
theorem eventually_lintegral_crossoverArcIntervalLogarithmicPairs_le
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R r : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) (hr : 0<r)
    (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) (hψ₀ : ∀ z,ψ z≠⊤) (hRad : ∀ z,‖z‖>R→ψ z=0)
    (hV : (∫⁻ z,ψ z)≠⊤) (hV₀ : 0<(∫⁻ z,ψ z).toReal) :
    ∀ η>0,∀ᶠ n in atTop,
      let A := crossoverArcDiscreteInterval (l n) d
      let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
      (∫⁻ X : BandMatrix (1+k n) (l n+1),
        ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X (a n) ε),
          ψ z*crossoverRingArcLogarithmicCompanion A (a n) ε r (X,z) ∂matrixLaw (1+k n) (l n+1))≤
        ENNReal.ofReal ((d:ℝ)*(∫⁻ z,ψ z).toReal/Real.pi*((d:ℝ)*r^2+(d:ℝ)*Real.sqrt (3*τ/2)*r)+η) := by
  intro η hη
  let V := (∫⁻ z,ψ z).toReal
  let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  let P₀ := (d:ℝ)*V/Real.pi
  let β := (d:ℝ)*r^2+(d:ℝ)*Real.sqrt (3*τ/2)*r
  let C₀ := P₀*Real.exp β
  let mass n := crossoverRingArcWeightedRootMeasure (W:=1+k n) (crossoverArcDiscreteInterval (l n) d)
    (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) ψ univ
  let P n := (mass n).toReal
  have hP₀ : 0<P₀ := div_pos (mul_pos hd hV₀) Real.pi_pos
  have hC₀ : 0<C₀ := mul_pos hP₀ (Real.exp_pos _)
  have hE : ENNReal.ofReal V=∫⁻ z,ψ z := ENNReal.ofReal_toReal hV
  let ν := (volume : Measure ℂ).withDensity ψ
  have hνV : ν univ=∫⁻ z,ψ z := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hSupp : ∀ᵐ z ∂ν,z∈closedBall (0:ℂ) R := by
    rw [ae_iff]
    change ν (closedBall (0:ℂ) R)ᶜ=0
    rw [withDensity_apply _ measurableSet_closedBall.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
    exact hRad z (lt_of_not_ge (by simpa only [Set.mem_compl_iff,mem_closedBall,dist_zero_right] using hz))
  have hT := tendsto_lintegral_crossoverArcIntervalPinDensity_zero_weighted hτ l k hl hk hLen hRatio
    d a hB ha (isCompact_closedBall (0:ℂ) R).isBounded ν hSupp (hνV ▸ hV)
  have hLim : ENNReal.ofReal ((d:ℝ)/Real.pi)*ν univ=ENNReal.ofReal P₀ := by
    rw [hνV,← hE,← ENNReal.ofReal_mul (div_nonneg hd.le Real.pi_pos.le)]
    congr 1
    unfold P₀
    ring
  have hMass : Tendsto mass atTop (𝓝 (ENNReal.ofReal P₀)) := by
    rw [hLim] at hT
    refine hT.congr fun n ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hψ
      (ae_of_all _ fun z ↦ (hψ₀ z).lt_top)]
    exact (crossoverArcIntervalWeightedRootMeasure_mass (k n) d (a n) ψ hψ hψ₀).symm
  have hP : Tendsto P atTop (𝓝 P₀) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hMass
    change Tendsto P atTop (𝓝 ((ENNReal.ofReal P₀).toReal)) at h
    rwa [ENNReal.toReal_ofReal hP₀.le] at h
  have hS : 0<S := by change 0<3*τ/2; positivity
  have ht : 0<S⁻¹ := inv_pos.mpr hS
  have hMpos := (crossoverArcShortArcSecondMoment_bounds (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd d.property.2 S.coe_nonneg (sq_nonneg r)).1
  have hLog := crossoverArcShortArcSecondMoment_log_le_linear (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd d.property.2 S.coe_nonneg (sq_nonneg r)
  rw [Real.sqrt_mul S.coe_nonneg,Real.sqrt_sq hr.le,← mul_assoc] at hLog
  have hM := (div_le_iff₀ hd).mp ((Real.log_le_iff_le_exp (div_pos hMpos hd)).mp hLog)
  let f (C : ℝ) := P₀*Real.log (C/P₀)
  have hf : ContinuousAt f C₀ :=
    (ContinuousAt.div_const continuous_id.continuousAt P₀).log (div_pos hC₀ hP₀).ne' |>.const_mul P₀
  have hNear : ∀ᶠ C in 𝓝[>] C₀,f C<f C₀+η/2 :=
    (hf.tendsto.eventually_lt_const (lt_add_of_pos_right _ (half_pos hη))).filter_mono nhdsWithin_le_nhds
  have hAbove : ∀ᶠ C in 𝓝[>] C₀,C₀<C := self_mem_nhdsWithin
  obtain ⟨C,hC,hF⟩ := (hAbove.and hNear).exists
  have hCpos : 0<C := hC₀.trans hC
  have hDensity : ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
      S d (r^2)/Real.pi)<ENNReal.ofReal (C/V) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (div_pos hCpos hV₀)).mpr
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hM Real.pi_pos.le) ?_
    apply (lt_div_iff₀ hV₀).mpr
    convert hC using 1
    change (Real.exp β*(d:ℝ)/Real.pi)*V=P₀*Real.exp β
    unfold P₀
    ring
  have hCircle := eventually_crossoverArcIntervalWeightedCompanionMoment_le_sphere hτ l k hl hk hLen hRatio
    d hr hB hR hDensity ψ hψ hψ₀ hRad
  have hProduct : ENNReal.ofReal (C/V)*(∫⁻ z,ψ z)=ENNReal.ofReal C := by
    rw [← hE,← ENNReal.ofReal_mul (div_nonneg hCpos.le hV₀.le),div_mul_cancel₀ _ hV₀.ne']
  have hF₀ : f C₀=P₀*β := by
    unfold f C₀
    have hRat : P₀*Real.exp β/P₀=Real.exp β := by
      rw [mul_comm P₀, mul_div_cancel_right₀ _ hP₀.ne']
    rw [hRat,Real.log_exp]
  have hBound : ∀ᶠ n in atTop,P n*Real.log (C/P n)<P₀*β+η := by
    rw [hF₀] at hF
    have hLogC := (Real.continuousAt_log (div_pos hCpos hP₀).ne').tendsto.comp
      (tendsto_const_nhds.div hP hP₀.ne')
    have ht := hP.mul hLogC
    exact ht.eventually_lt_const (by dsimp only [f] at hF; linarith only [hF,hη])
  filter_upwards [hCircle,hP.eventually_const_lt hP₀,
    hMass.eventually_lt_const ENNReal.ofReal_lt_top,hBound] with n hn hPos hFin hBnd
  dsimp only
  refine (lintegral_crossoverRingArcLogarithmicCompanion_le_circle
    (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
    (crossoverArcIntervalPinGauge d (a n)) (measurable_crossoverArcIntervalPinGauge d (a n))
    ψ hψ hr hPos hCpos (ENNReal.ofReal_toReal hFin.ne).symm
    (fun w hw ↦ (hn (a n) (ha n) w hw).trans_eq hProduct)).trans
      (ENNReal.ofReal_le_ofReal hBnd.le)

/-- Logarithmic pair energy of the points rescaled by `1/m`, each with
mass `1/(d*m^2)`. The logarithmic kernel has integral one. -/
def crossoverArcDiskScaledLogarithmicPairMoment (k : ℕ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) (s m : ℝ) (g : ℂ→ℝ≥0∞) : ℝ≥0∞ :=
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  ENNReal.ofReal ((((d:ℝ)*m^2)^2*(Real.pi*s^2))⁻¹)*
    ∫⁻ X : BandMatrix (1+k) (l+1),
      ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
        g ((z:ℂ)/(m:ℂ))*crossoverRingArcLogarithmicCompanion A a ε (s*m) (X,z)
      ∂matrixLaw (1+k) (l+1)

theorem eventually_crossoverArcDiskScaledLogarithmicPairMoment_le
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R s m : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) (hs : 0<s) (hm : 0 < m)
    (g : ℂ→ℝ≥0∞) (hg : Measurable g) (hg₀ : ∀ z,g z≠⊤) (hRad : ∀ z,‖z‖ > R → g z=0)
    (hV : (∫⁻ z,g z)≠⊤) (hV₀ : 0<(∫⁻ z,g z).toReal) :
    ∀ η>0,∀ᶠ n in atTop,
      crossoverArcDiskScaledLogarithmicPairMoment (k n) d (a n) s m g≤
        ENNReal.ofReal ((1+Real.sqrt (3*τ/2)/(s*m))*(∫⁻ z,g z).toReal/Real.pi^2+η) := by
  intro η hη
  let V := (∫⁻ z,g z).toReal
  let ψ (z : ℂ) := g (z/(m:ℂ))
  let C := (((d:ℝ)*m^2)^2*(Real.pi*s^2))⁻¹
  have hC : 0<C := by unfold C; positivity
  have hmC : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hψ : Measurable ψ := hg.comp (measurable_id.div_const _)
  have hψR (z : ℂ) (hz : ‖z‖>R*m) : ψ z=0 := by
    apply hRad
    change R<‖z/(m:ℂ)‖
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le,lt_div_iff₀ hm]
    exact hz
  have hψV : (∫⁻ z,ψ z)=ENNReal.ofReal (m^2)*(∫⁻ z,g z) := by
    rw [lintegral_complex_mul_left_scaling (m:ℂ) hmC ψ,Complex.norm_real,Real.norm_of_nonneg hm.le]
    congr 1
    apply lintegral_congr
    intro z
    simp only [ψ,mul_comm (m:ℂ) z,mul_div_cancel_right₀ _ hmC]
  have hψFin : (∫⁻ z,ψ z)≠⊤ := by rw [hψV]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV
  have hψReal : (∫⁻ z,ψ z).toReal=m^2*V := by
    rw [hψV,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg m)]
  have hψPos : 0<(∫⁻ z,ψ z).toReal := by rw [hψReal]; exact mul_pos (sq_pos_of_pos hm) hV₀
  filter_upwards [eventually_lintegral_crossoverArcIntervalLogarithmicPairs_le hτ l k hl hk hLen hRatio
    d hd a hB ha (mul_nonneg hR hm.le) (mul_pos hs hm) ψ hψ (fun z ↦ hg₀ (z/(m:ℂ))) hψR
    hψFin hψPos (η/C) (div_pos hη hC)] with n hn
  unfold crossoverArcDiskScaledLogarithmicPairMoment
  refine (mul_le_mul' le_rfl hn).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC.le,hψReal]
  congr 1
  unfold C
  field_simp [hd.ne',hm.ne',hs.ne',Real.pi_pos.ne']
  ring

end NHBandPoisson
