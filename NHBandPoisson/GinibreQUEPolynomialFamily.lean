module

public import NHBandPoisson.GinibreFamilyWindowTail
public import NHBandPoisson.GinibreQUEPolynomialScales

/-! A polynomial-size deterministic Hermitian family satisfies the
simultaneous logarithmic wide-band estimate of Corollary 1.6. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem ginibreFamilyPolynomial_budget {N L J C D : ℝ}
    (hN : 1≤N) (hLN : L≤N) (hJC : J≤N^C)
    (hC : 0≤C) :
    let E := D+C+2
    let q := N^(-E)
    2*N*(2*q+L*(2*q)+J*(2*q))≤12*N^(-D) := by
  intro E q
  have hn : 0<N := zero_lt_one.trans_le hN
  have hq : 0≤q := Real.rpow_nonneg hn.le _
  have hBound (p : ℝ) (hp : p-E≤-D) : N^p*q≤N^(-D) := by
    unfold q
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hp])
  have h₁ : N*q≤N^(-D) := by
    simpa only [Real.rpow_one] using hBound 1 (by unfold E; linarith only [hC])
  have h₂ : N*(L*q)≤N^(-D) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLN hq) hn.le).trans ?_
    rw [← mul_assoc,← pow_two,← Real.rpow_natCast]
    exact hBound 2 (by unfold E; linarith only [hC])
  have h₃ : N*(J*q)≤N^(-D) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJC hq) hn.le).trans ?_
    have h : N*N^C=N^(1+C) := by
      rw [Real.rpow_add hn,Real.rpow_one]
    rw [← mul_assoc,h]
    exact hBound (1+C) (by unfold E; linarith)
  nlinarith only [h₁,h₂,h₃]

set_option maxHeartbeats 16000000 in
theorem ginibreQUE_polynomial_family {w L : ℕ→ℕ} {δ C D : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C) (hD : 0<D)
    (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ (w n+1)*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((w n:ℝ)+1)^2 /
      ((((w n+1)*L n:ℕ):ℝ)*Real.log (((w n+1)*L n:ℕ):ℝ))) atTop atTop)
    (J : ℕ→Type*) [∀ n,Fintype (J n)]
    (A : ∀ n,J n→BandMatrix (w n+1) (L n))
    (hA : ∀ n j,(A n j).IsHermitian) (hOp : ∀ n j,‖A n j‖≤1)
    (hCard : ∀ n,(Fintype.card (J n):ℝ)≤(((w n+1)*L n:ℕ):ℝ)^C) :
    ∃ K>0,HasPolynomialTail (fun n ↦ w n+1) L D (fun n ↦
      eigenlineWindowFailures (bulk δ)
        (ginibreBulkQUEFamilyGoodProjectors (A n) (K*delocalizationMassAmplitude (w n+1) (L n))
          (K*delocalizationMassAmplitude (w n+1) (L n)))) := by
  let W (n : ℕ) := w n+1
  let a (n : ℕ) := delocalizationMassAmplitude (W n) (L n)
  let E := D+C+2
  have hE : 0<E := by unfold E; positivity
  obtain ⟨M,W₀,hM,hMass⟩ := finiteIntensityMassRangeEstimate_of_prefactorComparison polynomialRingPrefactorComparison
    δ E hδ hδ' hE
  let b := 2*(Real.exp 1-1)*M
  let d := Real.sqrt (8*E)
  let K := 3*b+4*d
  have hb : 0≤b := by
    have hExp : 0≤Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    unfold b
    positivity
  have hd : 0<d := Real.sqrt_pos.mpr (by positivity)
  have hK : 0<K := by unfold K; positivity
  have hAmp : Tendsto a atTop (𝓝 0) := tendsto_delocalizationMassAmplitude_of_logScale W L (by
    simpa only [W,Nat.cast_succ] using hScale)
  have hA₁ : ∀ᶠ n in atTop,a n≤1 := (hAmp.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  have hLog : ∀ᶠ n in atTop,M*(a n+a n^2)≤1 := by
    have h := (hAmp.add (hAmp.pow 2)).const_mul M
    simp only [zero_pow (show (2:ℕ)≠0 by omega),zero_add,mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  have hSmall : ∀ᶠ n in atTop,(b+d)*a n≤1 := by
    have h := hAmp.const_mul (b+d)
    rw [mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  have hW := (tendsto_widthMinusOne_of_delocalizedBlockScale w L hN hScale).eventually_ge_atTop W₀
  have hLw := (tendsto_blockCount_div_width_of_delocalizedBlockScale w L hN hScale).eventually_le_const zero_lt_one
  refine ⟨K,hK,12,by norm_num,?_⟩
  filter_upwards [hA₁,hLog,hSmall,hW,hLw] with n ha₁ hLog' hSmall' hW₀ hLw'
  let N := ((W n*L n:ℕ):ℝ)
  let q := N^(-E)
  let t := d*a n
  let ε := delocalizedBlockMassTolerance M (W n) (L n)
  let r := logMassScaleWithQuadratic 1 M (W n) (L n)
  let μ := rightEigenpairIntensity (W n) (L n)
  have hwn : 0<W n := Nat.succ_pos _
  have hl : 0<L n := by have := hL n; omega
  have hN₁ : 1≤N := by unfold N; exact_mod_cast Nat.mul_pos hwn hl
  have hN' : 0≤N := zero_le_one.trans hN₁
  have ha : 0≤a n := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hε : 0≤ε := delocalizedBlockMassTolerance_nonneg M hM.le _ _
  have ht : 0≤t := mul_nonneg hd.le ha
  have hε' : ε≤b*a n := delocalizedBlockMassTolerance_le_amp _ _ hM.le ha₁ hLog'
  have ht' : ε+t≤1 := by
    have h : ε+t≤b*a n+t := add_le_add hε' le_rfl
    rw [add_mul] at hSmall'
    exact h.trans hSmall'
  have hLL : L n≤W n := by
    have h := (div_le_one (show 0<(w n:ℝ)+1 by positivity)).mp hLw'
    unfold W
    exact_mod_cast h
  have hM' : μ (Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε (W n) (L n))≤ENNReal.ofReal q := by
    have hr : 0≤r := by
      change 0≤M*(a n+1*(a n)^2)
      positivity
    exact (rightEigenpairIntensity_bulkFlatnessFailure_le_massRange hwn (hL n) δ r hr).trans
      (hMass (W n) (L n) (hW₀.trans (Nat.le_succ _)) hwn (hL n) hLL)
  obtain ⟨hG₁,hG₂⟩ := exp_ginibreQUE_amp_tail_le (W n) (L n) hwn hl hE
    ((le_add_of_nonneg_left hε).trans ht')
  let S := ginibreBulkQUEFamilyGoodProjectors (A n) ε (t+3*(ε+t))
  have hFail : matrixLaw (W n) (L n) (eigenlineWindowFailures (bulk δ) S)≤
      ENNReal.ofReal (2*N*(2*q+(L n:ℝ)*(2*q)+(Fintype.card (J n):ℝ)*(2*q))) := by
    refine (measure_ginibreBulkFamilyFailures_le (L n) (w n) (hL n) (A n) (hA n) (hOp n)
      δ hε ht ht ht').trans ?_
    let e := ENNReal.ofReal q
    let d₁ := ENNReal.ofReal (Real.exp (-(W n:ℝ)*min (t^2) t/8))
    let d₂ := ENNReal.ofReal (Real.exp (-((W n:ℝ)*(L n:ℝ))*min (t^2) t/8))
    let E₀ := Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε (W n) (L n)
    let n₀ := ((W n*L n:ℕ):ℝ≥0∞)
    let l₀ := (L n:ℝ≥0∞)
    let j₀ := (Fintype.card (J n):ℝ≥0∞)
    have hG₁' : d₁≤e := ENNReal.ofReal_le_ofReal hG₁
    have hG₂' : d₂≤e := ENNReal.ofReal_le_ofReal (by simpa only [q,N,Nat.cast_mul,t,d,a] using hG₂)
    have hG : l₀*(2*d₁)+j₀*(2*d₂)≤l₀*(2*e)+j₀*(2*e) :=
      add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hG₁')) (mul_le_mul' le_rfl (mul_le_mul' le_rfl hG₂'))
    have hh : 2*n₀*(2*μ E₀+(l₀*(2*d₁)+j₀*(2*d₂)))≤2*n₀*(2*e+(l₀*(2*e)+j₀*(2*e))) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hM') hG)
    refine hh.trans_eq ?_
    have hq : 0≤q := Real.rpow_nonneg hN' _
    symm
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,N,e,n₀,l₀,j₀]
    simp only [Nat.cast_mul]
    ring
  have hLdim : (L n:ℝ)≤N := by unfold N; exact_mod_cast Nat.le_mul_of_pos_left _ hwn
  have hReal := ginibreFamilyPolynomial_budget hN₁ hLdim (hCard n) hC.le (D:=D)
  have hT₁ : ε≤K*a n := hε'.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith only [hb,hd.le]) ha)
  have hT₂ : t+3*(ε+t)≤K*a n := by unfold K t; nlinarith only [hε']
  have hS : S⊆ginibreBulkQUEFamilyGoodProjectors (A n) (K*a n) (K*a n) := by
    intro P hP
    refine ⟨fun i ↦ (hP.1 i).trans hT₁,?_⟩
    intro hBad
    obtain ⟨j,hj⟩ := hBad
    exact hP.2 ⟨j,hT₂.trans_lt hj⟩
  have hSub : eigenlineWindowFailures (bulk δ)
      (ginibreBulkQUEFamilyGoodProjectors (A n) (K*a n) (K*a n))⊆eigenlineWindowFailures (bulk δ) S := by
    intro X h
    rcases h with ⟨j,hj,hP⟩|⟨j,hj,hP⟩
    · exact Or.inl ⟨j,hj,fun hs ↦ hP (hS hs)⟩
    · exact Or.inr ⟨j,hj,fun hs ↦ hP (hS hs)⟩
  exact (measure_mono hSub).trans (hFail.trans (ENNReal.ofReal_le_ofReal hReal))

end NHBandPoisson
