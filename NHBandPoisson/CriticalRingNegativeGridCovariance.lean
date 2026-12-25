module

public import NHBandPoisson.RingDiscreteMassAutocovariance

/-! In a critical sequence, the negative continuum covariance
persists at a macroscopic finite grid separation. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringWindowGridCovariance (W L : ℕ) [NeZero L] (left : Bool) (U : Set ℂ) (b : Fin L) : ℝ :=
  ∫ x, (x b-1)*(x 0-1) ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))

set_option maxHeartbeats 3000000 in
theorem exists_eventually_ringWindowGridCovariance_negative_at_macroscopic_separation
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool, ∃ b : Fin (k n+1),
      c ≤ dist (blockCoordinate b : UnitAddCircle) 0 ∧
        ringWindowGridCovariance (m n+2) (k n+1) left (U n) b ≤ -c := by
  have hA : 0 < ratio+1 := by positivity
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  have hR : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ 1 :=
    (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  obtain ⟨C,hC,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    m k hk hK hWidth hRatio₀.le hRatio r hr hr' hRadius U hU hSub hCount
  let B (c : ℝ) (n : ℕ) (left : Bool) := ∃ b : Fin (k n+1),
    c ≤ dist (blockCoordinate b : UnitAddCircle) 0 ∧
      ringWindowGridCovariance (m n+2) (k n+1) left (U n) b ≤ -c
  have hEach (left : Bool) : ∃ c > (0:ℝ), ∀ᶠ n in atTop, B c n left := by
    by_contra! hFail
    let d (p : ℕ) : ℝ := 1/((p:ℝ)+1)
    have hBad (p : ℕ) : ∃ᶠ n in atTop, ¬B (d p) n left :=
      hFail (d p) (by dsimp [d]; positivity)
    obtain ⟨ψ,hψ,hψBad⟩ := extraction_forall_of_frequently hBad
    obtain ⟨φ,hφ,R,hWeak,_,_,hBoth⟩ := hComp left ψ hψ
    let σ := ψ ∘ φ
    let L (n : ℕ) := k (σ n)+1
    let W (n : ℕ) := m (σ n)+2
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨Nat.succ_ne_zero _⟩
    let K := circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    have hσ := (hψ.comp hφ).tendsto_atTop
    have hKσ := hK.comp hσ
    have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hKσ
    have hUpper E hE := (hBoth E hE).1
    have hI : Tendsto (fun n ↦ ringWindowCovarianceFourierPath (W n) (L n) left (U (σ n))) atTop (𝓝 K) :=
      tendsto_ringWindowCovarianceFourierPath_of_weakLimit (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n))
        hKσ (hWidth.comp hσ) hA zero_le_one (hσ.eventually hScale) (r ∘ σ)
        (fun n ↦ hr (σ n)) (fun n ↦ hr' (σ n)) (hσ.eventually hR) left (U ∘ σ)
        (fun n ↦ hU (σ n)) (fun n ↦ hSub (σ n)) (hσ.eventually hCount) hWeak
        (Real.sqrt_pos.mpr hRatio₀) hC hUpper
    obtain ⟨hZero,_,t,hNeg⟩ := ringMassProfileCovariance_signs_of_windowWeakLimit
      (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n)) hKσ left (U ∘ σ)
      (fun n ↦ hU (σ n)) (hσ.eventually hBulk) (hσ.eventually hCount) hWeak hRatio₀ hC hUpper
    have hEq := (hasSum_ringWindowMassCovarianceFourierSeries_of_weakLimit
      (m ∘ σ) (k ∘ σ) (fun n ↦ hk (σ n)) hKσ left (U ∘ σ) (fun n ↦ hU (σ n))
      (hσ.eventually hBulk) (hσ.eventually hCount) hWeak (Real.sqrt_pos.mpr hRatio₀) hC hUpper).2
    let u : UnitAddCircle := ((t:ℝ):UnitAddCircle)
    have hUneg : (K u).re < 0 := by
      change (K ((t:ℝ):UnitAddCircle)).re < 0
      rw [hEq t,Complex.ofReal_re]
      exact hNeg
    have hUpos : 0 < (K 0).re := by
      have h := congrArg Complex.re (hEq (0:unitInterval))
      rw [show (((0:unitInterval):ℝ):UnitAddCircle) = 0 by exact AddCircle.coe_zero (1:ℝ),Complex.ofReal_re] at h
      exact h.symm ▸ hZero
    have hu : u ≠ 0 := by
      intro he
      rw [he] at hUneg
      exact (not_lt_of_ge hUpos.le) hUneg
    obtain ⟨b,hb⟩ := exists_ringSiteTime_tendsto_circle L (fun _ ↦ Nat.succ_pos _) hL u
    have hV := (Complex.continuous_re.tendsto (K u)).comp
      (tendsto_ringWindowGridCovariance_of_interpolation W L left (U ∘ σ)
        (fun n ↦ hU (σ n)) hI b hb)
    have hCov : Tendsto (fun n ↦ ringWindowGridCovariance (W n) (L n) left (U (σ n)) (b n))
        atTop (𝓝 (K u).re) := by
      refine hV.congr fun n ↦ ?_
      change (∫ x, (((x (b n)-1)*(x 0-1):ℝ):ℂ)
        ∂(ringWindowPhysicalBlockMassProbability (W n) (L n) left (U (σ n)) : Measure (Fin (L n) → ℝ))).re = _
      rw [integral_complex_ofReal (f := fun (x : Fin (L n) → ℝ) ↦ (x (b n)-1)*(x 0-1)),Complex.ofReal_re]
      rfl
    let ε := min (dist u 0) (-(K u).re)/2
    have hε : 0 < ε := div_pos (lt_min (dist_pos.mpr hu) (neg_pos.mpr hUneg)) zero_lt_two
    have hd : ε < dist u 0 :=
      (half_lt_self (lt_min (dist_pos.mpr hu) (neg_pos.mpr hUneg))).trans_le (min_le_left _ _)
    have hv : (K u).re < -ε := by
      have h := (half_lt_self (lt_min (dist_pos.mpr hu) (neg_pos.mpr hUneg))).trans_le (min_le_right _ _)
      exact lt_neg.mpr h
    have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hDist := (hb.dist tendsto_const_nhds).eventually (Ioi_mem_nhds hd)
    have hVal := hCov.eventually (Iio_mem_nhds hv)
    have hThreshold := (ht.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds hε)
    obtain ⟨n,hn⟩ := (hDist.and (hVal.and hThreshold)).exists
    obtain ⟨hDn,hVn,hTn⟩ := hn
    exact hψBad (φ n) ⟨b n,hTn.le.trans hDn.le,hVn.le.trans (neg_le_neg hTn.le)⟩
  obtain ⟨c₀,hc₀,h₀⟩ := hEach false
  obtain ⟨c₁,hc₁,h₁⟩ := hEach true
  refine ⟨min c₀ c₁,lt_min hc₀ hc₁,?_⟩
  filter_upwards [h₀,h₁] with n hn₀ hn₁ left
  cases left
  · obtain ⟨b,hd,hv⟩ := hn₀
    exact ⟨b,(min_le_left _ _).trans hd,hv.trans (neg_le_neg (min_le_left _ _))⟩
  · obtain ⟨b,hd,hv⟩ := hn₁
    exact ⟨b,(min_le_right _ _).trans hd,hv.trans (neg_le_neg (min_le_right _ _))⟩

theorem exists_calibratedOriginRingDisks_negativeGridCovariance
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool, ∃ b : Fin (k n+1),
        c ≤ dist (blockCoordinate b : UnitAddCircle) 0 ∧
          ringWindowGridCovariance (m n+2) (k n+1) left (ball 0 (r n)) b ≤ -c := by
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hScale hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans_eq
      (by simp only [Function.comp_apply,div_eq_mul_inv])
  exact exists_eventually_ringWindowGridCovariance_negative_at_macroscopic_separation
    m k hk hK hWidth hRatio₀ hRatio r (fun n ↦ (hr n).1) hR₁ hRadius
    (fun n ↦ ball 0 (r n)) (fun _ ↦ measurableSet_ball) (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le)
    (hCount.mono fun _ hn ↦ hn.2.symm ▸ hτ)

end NHBandPoisson
