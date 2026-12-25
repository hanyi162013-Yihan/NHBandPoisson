module

public import CrossoverArcPoissonTransportIntensity
public import CrossoverArcShortWindowDiscard

/-! The independently shifted arc pencils satisfy the quantitative
Poisson transport bound used in the Poisson endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

/-- The Poisson comparison for the independently shifted arcs of the
crossover proof, on pairwise disjoint compact spectral windows. -/
theorem eventually_exists_crossoverArcPoissonTransport
    {I J : Type*} [Fintype I] [Fintype J] {T : ℝ} (hT : 3≤T)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T)
    (hJ : (Fintype.card J:ℝ)*d=1) (s : ∀ n,J→Fin (l n+1))
    {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (hVol : 0<volume.real (⋃ i,D i)) {δ : ℝ} (hδ : 0<δ)
    (hDiam : ∀ u∈⋃ i,D i,∀ v∈⋃ i,D i,‖v-u‖≤δ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n in atTop,
      let U := ⋃ i,D i
      let A j := crossoverArcRotateSet (s n j) (crossoverArcDiscreteInterval (l n) d)
      let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
      let ν i := (volume (D i)/ENNReal.ofReal Real.pi).toNNReal
      ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
        Γ.map Prod.fst=crossoverArcShiftedCountLaw (W:=1+k n) A (fun _ ↦ 0) ε (T^10) D ∧
        Γ.map Prod.snd=poissonCountVectorLaw ν ∧
        (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
          ENNReal.ofReal ((volume.real U)^2*(d:ℝ)/Real.pi^2*(2+458*(T⁻¹)^2))+
          2*(Fintype.card J:ℝ≥0∞)*
            ENNReal.ofReal ((2*volume.real U*δ^2/(Real.pi*Real.log 2))*d*(d+T*d^2/6)+η)+
          ENNReal.ofReal (volume.real U/Real.pi*Real.sqrt 229*T⁻¹) := by
  let U := ⋃ i,D i
  let m := T^10
  let ν i := (volume (D i)/ENNReal.ofReal Real.pi).toNNReal
  have hT₀ : 0 < T := by linarith
  have hm : 0 < m := by unfold m; positivity
  have hτ : 0 < 2*T/3 := by positivity
  have hU : IsCompact U := isCompact_iUnion hD
  have hν (i : I) : (ν i:ℝ)=volume.real (D i)*(1/Real.pi) := by
    change ((volume (D i)/ENNReal.ofReal Real.pi).toNNReal:ℝ)=_
    rw [ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_div,ENNReal.toReal_ofReal Real.pi_pos.le]
    simp only [measureReal_def,div_eq_mul_inv,one_mul]
  have hc₁ : (∑ _ : J,(d:ℝ)/Real.pi)=1/Real.pi := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,hJ]
  have hc₂ : (∑ _ : J,((d:ℝ)/Real.pi)^2)=(d:ℝ)/Real.pi^2 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,← mul_div_assoc,pow_two,← mul_assoc,hJ,one_mul]
  have hMom := eventually_integral_crossoverArcPoissonCombinedDiskShiftIntensity_moments
    hT l k hl hk hLen hRatio (fun _ : J ↦ d) (fun _ ↦ hd) (fun _ ↦ hCount) s (fun _ _ _ ↦ 0)
    (B:=0) le_rfl (by simp) hU
  have hDiscard := eventually_lintegral_sum_crossoverArcShiftedDiscardedCount_le
    hτ l k hl hk hLen hRatio d hd s hm hU hVol hδ hDiam hη
  filter_upwards [hMom,hDiscard] with n hMomN hDiscardN
  let A j := crossoverArcRotateSet (s n j) (crossoverArcDiscreteInterval (l n) d)
  let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let V := BandMatrix (1+k n) (l n+1)
  let σ := matrixLaw (1+k n) (l n+1)
  let f (j : J) := crossoverRingArcDiskShiftIntensity (W:=1+k n) (A j) 0 ε m d
  let K (j : J) := (((1+k n)*(A j).card:ℕ):ℝ)/(Real.pi*m^2)
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  have hF j : Measurable (f j) := measurable_crossoverRingArcDiskShiftIntensity _ _ _ _ _
  have hBd (j : J) (p : V × ℂ) : ‖f j p‖≤K j := by
    have h := crossoverRingArcDiskShiftIntensity_bounds (W:=1+k n) (A j) 0 ε hm hd p
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  obtain ⟨Γ,hΓ₁,hΓ₂,hΓ⟩ := exists_crossoverArcShiftedPoissonTransport (W:=1+k n)
    (by omega) A (fun _ ↦ 0) hε hm (fun _ ↦ (d:ℝ)) (fun _ ↦ hd) hD hDis ν
  refine ⟨Γ,hΓ₁,hΓ₂,hΓ.trans ?_⟩
  have hS :
      (∫⁻ X,ENNReal.ofReal (∑ j,(∫ u in U,f j (X,u))^2) ∂σ)≤
        ENNReal.ofReal ((volume.real U)^2*(d:ℝ)/Real.pi^2*(2+458*(T⁻¹)^2)) := by
    rw [lintegral_crossoverArcIntensitySquares_eq σ hU f hF K hBd]
    apply ENNReal.ofReal_le_ofReal
    have h := hMomN.2
    rw [hc₂] at h
    exact h.trans_eq (by ring)
  have hR :
      (∫⁻ X,ENNReal.ofReal (∑ i,|(∑ j,∫ u in D i,f j (X,u))-(ν i:ℝ)|) ∂σ)≤
        ENNReal.ofReal (volume.real U/Real.pi*Real.sqrt 229*T⁻¹) := by
    refine (lintegral_crossoverArcIntensityRateMismatch_le σ hD hDis f hF K hBd (1/Real.pi) ν hν).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h := hMomN.1
    rw [hc₁] at h
    exact h.trans_eq (by ring)
  have hN : ∀ (n : ℕ),ENNReal.ofReal (multipleHitCount (n:ℝ))=(crossoverArcDiscardedCount n:ℝ≥0∞) := by
    intro z
    unfold multipleHitCount crossoverArcDiscardedCount
    have hCast : (2:ℝ)≤(z:ℝ) ↔ 2≤z := by exact_mod_cast Iff.rfl
    by_cases hz : 2≤z
    · rw [ite_eq_left (hCast.mpr hz),ite_eq_left hz,ENNReal.ofReal_natCast]
    · rw [ite_eq_right (fun h ↦ hz (hCast.mp h)),ite_eq_right hz,ENNReal.ofReal_zero,Nat.cast_zero]
  have hE :
      (∫⁻ X,∫⁻ t : J → ℂ,∑ j,ENNReal.ofReal
        (multipleHitCount (crossoverArcShiftedWindowCount (A j) 0 ε U (X,t j):ℝ))
        ∂Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m) ∂σ)≤
        (Fintype.card J:ℝ≥0∞)*
          ENNReal.ofReal ((2*volume.real U*δ^2/(Real.pi*Real.log 2))*d*(d+T*d^2/6)+η) := by
    simp only [hN]
    have h : 3*(2*T/3)/2=T := by ring
    simpa only [h,crossoverArcShiftedWindowCount,measureReal_def] using hDiscardN
  exact (add_le_add (add_le_add hS (mul_le_mul' le_rfl hE)) hR).trans_eq (by simp only [U,mul_assoc])

end NHBandPoisson
