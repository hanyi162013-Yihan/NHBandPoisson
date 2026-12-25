module

public import CrossoverArcDiskVariance
public import NHBandPoisson.CrossoverArcDiskShiftIntensity
public import NHBandPoisson.CrossoverPoissonArcBalance

/-! The manuscript's disk radius and smoothing scales give a quadratic
bound in the inverse crossover time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem poissonDiskScales {T : ℝ} (hT : 3≤T) :
    let q := T⁻¹
    0<q ∧ q≤1 ∧ 8*q^5≤q^2 ∧ q^2+2*q^5≤1 := by
  intro q
  have hT₀ : 0<T := by linarith
  have hq : 0<q := inv_pos.mpr hT₀
  have hq₃ : q≤1/3 := inv_le_of_inv_le₀ (by norm_num : (0:ℝ)<1/3) (by simpa using hT)
  have hq₁ : q≤1 := hq₃.trans (by norm_num)
  have hq2 := pow_le_pow_left₀ hq.le hq₃ 2
  have hq3 := pow_le_pow_left₀ hq.le hq₃ 3
  norm_num at hq2 hq3
  have h8 : 8*q^5≤q^2 := by
    calc
      _ = q^2*(8*q^3) := by ring
      _ ≤ q^2*1 := mul_le_mul_of_nonneg_left (by linarith only [hq3]) (sq_nonneg q)
      _ = _ := mul_one _
  refine ⟨hq,hq₁,h8,?_⟩
  have h5 : q^5≤q^2 := pow_le_pow_of_le_one hq.le hq₁ (by norm_num)
  linarith only [h5,hq2]

private theorem poissonDiskVariance_arithmetic {T : ℝ} (hT : 3≤T)
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T) (x : ℂ) :
    let q := T⁻¹
    let r := q^2
    let δ := q^5
    let s := r+4*δ
    let m := T^10
    let h := ((d:ℝ)*m^2)⁻¹
    volume.real (closedBall x (1+(r+2*δ)))*
      ((h/δ^2+(s/r)^2*(1+Real.sqrt T/(s*m))-(1-(r+2*δ))^2)/Real.pi)≤228*q^2 := by
  intro q r δ s m h
  obtain ⟨hq,hq₁,_,hR⟩ := poissonDiskScales hT
  have hT₀ : 0<T := by linarith
  have hT₁ : 1≤T := by linarith
  have hr : 0<r := by unfold r; positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hm : 0 < m := by unfold m; positivity
  have hs : 0<s := by unfold s; positivity
  let R := r+2*δ
  let Q := (s/r)^2
  let e := Real.sqrt T/(s*m)
  have hR₀ : 0≤R := by unfold R; positivity
  have hE₀ : 0≤e := by unfold e; positivity
  have hqT : T*q=1 := mul_inv_cancel₀ hT₀.ne'
  have hqTm : q^10*m=1 := by unfold m; rw [← mul_pow,mul_comm q T,hqT,one_pow]
  have hdTerm : h/δ^2≤2*q^2 := by
    have hEq : h/δ^2=q^10*(d:ℝ)⁻¹ := by
      unfold h δ m q
      field_simp [hd.ne',hT₀.ne']
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left hCount (pow_nonneg hq.le _)).trans ?_
    have hTc : q^10*(2*T)=2*q^9 := by unfold q; field_simp [hT₀.ne'] <;> ring
    rw [hTc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq₁ (by norm_num)) (by norm_num)
  have hRatio : s/r=1+4*q^3 := by
    unfold s r δ
    apply (div_eq_iff (pow_ne_zero _ hq.ne')).mpr
    ring
  have hQeq : Q=1+8*q^3+16*q^6 := by unfold Q; rw [hRatio]; ring
  have hQsub : Q-1≤24*q^2 := by
    rw [hQeq]
    linarith only [pow_le_pow_of_le_one hq.le hq₁ (show 2≤3 by norm_num),
      pow_le_pow_of_le_one hq.le hq₁ (show 2≤6 by norm_num)]
  have hQ : Q≤25 := by
    have hq2 : q^2≤1 := pow_le_one₀ hq.le hq₁
    linarith only [hQsub,hq2]
  have he : e≤q^2 := by
    have hS : Real.sqrt T≤T := Real.sqrt_le_self_iff.mpr (Or.inr hT₁)
    have hSmall : r*m ≤ s*m := mul_le_mul_of_nonneg_right (by unfold s; linarith) hm.le
    calc
      _ ≤ T/(s*m) := div_le_div_of_nonneg_right hS (mul_nonneg hs.le hm.le)
      _ ≤ T/(r*m) := div_le_div_of_nonneg_left hT₀.le (mul_pos hr hm) hSmall
      _ = q^7 := by unfold r m q; field_simp [hT₀.ne'] <;> ring
      _ ≤ _ := pow_le_pow_of_le_one hq.le hq₁ (by norm_num)
  have hCol : 1-(1-R)^2≤6*q^2 := by
    have h5 : q^5≤q^2 := pow_le_pow_of_le_one hq.le hq₁ (by norm_num)
    dsimp only [R,r,δ]
    nlinarith only [h5,sq_nonneg (q^2+2*q^5)]
  have hSq : (1+R)^2≤4 := by
    have h' : 1+R≤2 := by linarith only [hR]
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (by norm_num)
  have hN : h/δ^2+Q*(1+e)-(1-R)^2≤57*q^2 := by
    have h₀ : Q*e≤25*q^2 := mul_le_mul hQ he hE₀ (by norm_num)
    nlinarith only [h₀,hdTerm,hQsub,hCol]
  have hVol : volume.real (closedBall x (1+R))=Real.pi*(1+R)^2 := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0≤1+R)]
    change (1+R)^2*(NNReal.pi:ℝ)=Real.pi*(1+R)^2
    rw [NNReal.coe_real_pi,mul_comm]
  change volume.real (closedBall x (1+R))*((h/δ^2+Q*(1+e)-(1-R)^2)/Real.pi)≤_
  rw [hVol,show Real.pi*(1+R)^2*((h/δ^2+Q*(1+e)-(1-R)^2)/Real.pi)=
    (1+R)^2*(h/δ^2+Q*(1+e)-(1-R)^2) by field_simp [Real.pi_pos.ne']]
  calc
    _ ≤ (1+R)^2*(57*q^2) := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
    _ ≤ 4*(57*q^2) := mul_le_mul_of_nonneg_right hSq (by positivity)
    _ = _ := by ring

theorem eventually_integral_crossoverArcPoissonScaledDiskMassSquared_rate
    {T : ℝ} (hT : 3≤T) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (x : ℂ) :
    ∀ᶠ n in atTop,
      let D := closedBall x 1
      let m := T^10
      let h := ((d:ℝ)*m^2)⁻¹
      let N (X : BandMatrix (1+k n) (l n+1)) := (crossoverRingArcScaledRootSum
        (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
        m h (D.indicator (fun _ ↦ (1:ℝ≥0∞))) X).toReal
      (∫ X,(N X-1)^2 ∂matrixLaw (1+k n) (l n+1))≤229*(T⁻¹)^2 := by
  let q := T⁻¹
  let m := T^10
  have hT₀ : 0<T := by linarith
  obtain ⟨hq,_,hsmall,hR⟩ := poissonDiskScales hT
  have h := eventually_integral_crossoverArcScaledDiskMassSquared_sub_one_le (by positivity : 0<2*T/3)
    l k hl hk hLen hRatio d hd a hB ha (show 0 < m from by unfold m; positivity)
    (pow_pos hq 5) hsmall hR x (q^2) (sq_pos_of_pos hq)
  rw [show 3*(2*T/3)/2=T by ring] at h
  have hb := poissonDiskVariance_arithmetic hT d hd hCount x
  dsimp only at hb
  filter_upwards [h] with n hn
  dsimp only at hn ⊢
  refine hn.trans ?_
  linarith only [hb]

theorem eventually_integral_crossoverArcPoissonScaledDiskMassSquared_uniform_centers
    {T : ℝ} (hT : 3≤T) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    (d : unitInterval) (hd : 0<(d:ℝ)) (hCount : (d:ℝ)⁻¹≤2*T) (a : ∀ n,Fin (l n+1)→ℂ)
    {B R : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) (hR : 0≤R) :
    ∀ᶠ n in atTop,∀ x : ℂ,‖x‖≤R →
      let m := T^10
      let h := ((d:ℝ)*m^2)⁻¹
      let N (X : BandMatrix (1+k n) (l n+1)) := (crossoverRingArcScaledRootSum
        (crossoverArcDiscreteInterval (l n) d) (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
        m h ((closedBall x 1).indicator (fun _ ↦ 1)) X).toReal
      (∫ X,(N X-1)^2 ∂matrixLaw (1+k n) (l n+1))≤229*(T⁻¹)^2 := by
  classical
  let m := T^10
  let h := ((d:ℝ)*m^2)⁻¹
  have hm : 0 < m := by unfold m; positivity
  let J (n : ℕ) (x : ℂ) :=
    ∫ X : BandMatrix (1+k n) (l n+1), ((crossoverRingArcScaledRootSum (crossoverArcDiscreteInterval (l n) d)
      (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) m h
      ((closedBall x 1).indicator (fun _ ↦ 1)) X).toReal-1)^2 ∂matrixLaw (1+k n) (l n+1)
  let bad (n : ℕ) (x : ℂ) := ‖x‖≤R ∧ 229*(T⁻¹)^2<J n x
  let x₀ (n : ℕ) : ℂ := if hx : ∃ x,bad n x then hx.choose else 0
  have hx₀ (n : ℕ) : ‖x₀ n‖≤R := by
    unfold x₀
    split
    next hx => exact hx.choose_spec.1
    next => simpa using hR
  let a' (n : ℕ) (i : Fin (l n+1)) := a n i+
    if i∈crossoverArcDiscreteInterval (l n) d then (m:ℂ)*x₀ n else 0
  have ha' (n : ℕ) (i : Fin (l n+1)) : ‖a' n i‖≤B+m*R := by
    unfold a'
    split_ifs
    · refine (norm_add_le _ _).trans (add_le_add (ha n i) ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
      exact mul_le_mul_of_nonneg_left (hx₀ n) hm.le
    · simpa only [add_zero] using (ha n i).trans (le_add_of_nonneg_right (mul_nonneg hm.le hR))
  have hRate := eventually_integral_crossoverArcPoissonScaledDiskMassSquared_rate hT l k hl hk
    hLen hRatio d hd hCount a' (add_nonneg hB (mul_nonneg hm.le hR)) ha' 0
  filter_upwards [hRate] with n hn
  have hEq : J n (x₀ n)=∫ X : BandMatrix (1+k n) (l n+1),
      ((crossoverRingArcScaledRootSum (crossoverArcDiscreteInterval (l n) d) (a' n)
        (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) m h
        ((closedBall (0:ℂ) 1).indicator (fun _ ↦ 1)) X).toReal-1)^2 ∂matrixLaw (1+k n) (l n+1) := by
    apply integral_congr_ae
    filter_upwards with X
    have he := crossoverRingArcScaledRootSum_closedBall_eq_centered_profile (crossoverArcDiscreteInterval (l n) d)
      X (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) hm h (x₀ n)
    exact congrArg (fun c : ℝ≥0∞ ↦ (c.toReal-1)^2) he
  have hAbove : J n (x₀ n)≤229*(T⁻¹)^2 := hEq.le.trans hn
  intro x hx
  change J n x≤229*(T⁻¹)^2
  by_contra hFail
  have hEx : ∃ z,bad n z := ⟨x,hx,lt_of_not_ge hFail⟩
  have hBad : bad n (x₀ n) := by simpa only [x₀,dite_eq_left hEx] using hEx.choose_spec
  exact hBad.2.not_ge hAbove

end NHBandPoisson
