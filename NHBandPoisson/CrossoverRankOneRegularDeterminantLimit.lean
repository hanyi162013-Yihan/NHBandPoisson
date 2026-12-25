module

public import NHBandPoisson.CrossoverRankOneRegularDeterminantWindingExpansion
public import NHBandPoisson.CrossoverRankOneReferenceTightness
public import NHBandPoisson.CrossoverRankOneQuadraticLimitReal

/-! At each fixed winding the actual finite-width regular determinant
ratio converges in probability to the winding sign times a constant. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

private theorem tendsto_measureReal_norm_gt_of_mean_norm {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (f : (n : ℕ) → Ω n → ℂ) (z : ℂ)
    (hI : ∀ᶠ n in atTop, Integrable (f n) (μ n))
    (hF : Tendsto (fun n ↦ ∫ x, ‖f n x-z‖ ∂μ n) atTop (𝓝 0)) {t : ℝ} (ht : 0<t) :
    Tendsto (fun n ↦ (μ n).real {x | t<‖f n x-z‖}) atTop (𝓝 0) := by
  have hU := hF.div_const t
  rw [zero_div] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [hI] with n hn
    have h : {x | t<‖f n x-z‖}⊆{x | t≤‖f n x-z‖} := by
      intro x hx
      exact (show t<‖f n x-z‖ from hx).le
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg (f n x-z))
      (hn.sub (integrable_const z)).norm t
    exact (measureReal_mono h).trans ((le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hM))

theorem tendsto_crossoverRadialGeometricWidth (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    {r : ℝ} (hr : 0<r) (hr' : r<1) :
    Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r^(k n+1)) atTop (𝓝 0) := by
  have hW : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log r)
    (neg_pos.mpr (Real.log_neg hr hr'))).comp hW
  refine h.congr fun n ↦ ?_
  change (((k n+1:ℕ):ℝ))^(1:ℝ)*Real.exp (-(-Real.log r)*((k n+1:ℕ):ℝ))=_
  rw [Real.rpow_one,neg_neg,mul_comm (Real.log r),Real.exp_nat_mul,Real.exp_log hr]

set_option maxHeartbeats 3000000 in
theorem exists_tendsto_measureReal_crossoverRankOneRegularDeterminant_positive_ratio_tail
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let L (n : ℕ) := l n+1
    let W (n : ℕ) := ((k n+1:ℕ):ℝ)
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (‖a n‖^2) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℤ) {ε : ℝ}, 0<ε →
      Tendsto (fun n ↦ (Measure.prod (ν n) (ν n)).real
        {x | let b := crossoverRankOneReferenceIncrement (w n) (W n) true x
             let y i := crossoverRankOneReferenceIncrement (w n) (W n) false x i+
               crossoverRankOneWindingMean (L n) m
             let G := ginibreFlatAugmentedSiteEdge (L n) (a n)
             let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean (k n) (a n) y) (a n)
             ε<‖D.det/G.det-(-1:ℂ)^m*(c:ℂ)‖}) atTop (𝓝 0) := by
  intro L W w ν
  let q (n : ℕ) := ‖a n‖^2
  let w₀ (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let μ (n : ℕ) := Measure.prod (ν n) (ν n)
  let P := 24/δ^2
  let A := |τ|+1
  have hP : 0≤P := by unfold P; positivity
  have hA' : 0≤A := by unfold A; positivity
  have hW : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have hQ : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ := hBulk.mono fun n hn ↦
    ⟨sq_nonneg _,by dsimp [q]; linarith only [hn]⟩
  have hAsp : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n := by
    filter_upwards [hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith),
      hW.eventually_gt_atTop 0] with n hn hWn
    have h : (L n:ℝ)/W n≤A := (le_abs_self _).trans hn.le
    exact (div_le_iff₀ hWn).mp h
  have hw : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤P := by
    filter_upwards [hQ] with n hn
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ n j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos _) (Nat.zero_le (L n))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) (w₀ n)).trans
      ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
  obtain ⟨zR,hZ⟩ := exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_real_limit
    hδ hδ₁ a a₀ ha hA hBulk l hl W hW hAspect
  obtain ⟨ε₀,r,C,hε₀,hr₀,hr₁,hC,N,HD⟩ := exists_crossoverRankOneRegularDeterminant_winding_expansion hδ hδ₁
  let : ∀ n, IsFiniteMeasure (μ n) := fun _ ↦ inferInstance
  let z : ℂ := (zR:ℂ)
  refine ⟨Real.exp zR,Real.exp_pos _,fun m ε hε ↦ ?_⟩
  rw [Complex.ofReal_exp]
  let t n := crossoverRankOneWindingMean (L n) m
  let X (n : ℕ) := (Fin (L n) → ℝ)×(Fin (L n) → ℝ)
  let b (n : ℕ) (x : X n) : Fin (L n) → ℝ := crossoverRankOneReferenceIncrement (w n) (W n) true x
  let y (n : ℕ) (x : X n) (i : Fin (L n)) := crossoverRankOneReferenceIncrement (w n) (W n) false x i+t n
  let E (n : ℕ) (x : X n) := crossoverRankOneReferenceEnergy (w n) (W n) (t n) x
  let Q (n : ℕ) (x : X n) := crossoverRankOneRegularQuadraticTrace (a n) (b n x) (y n x)
  let R (n : ℕ) (x : X n) := (crossoverRankOneRegularSiteEdge (b n x) (y n x)
    (crossoverRankOneFiniteRegularMean (k n) (a n) (y n x)) (a n)).det/
      (ginibreFlatAugmentedSiteEdge (L n) (a n)).det
  obtain ⟨η,hη,hExp⟩ := (Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt) ε hε
  have hI : ∀ᶠ n in atTop, Integrable (Q n) (μ n) := by
    filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hn hWn
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    exact integrable_crossoverRankOneRegularQuadraticTrace_reference_winding (a n) hG (w₀ n) hWn.le (t n)
  have hTailQ := tendsto_measureReal_norm_gt_of_mean_norm μ Q z hI (hZ m) (half_pos hη)
  obtain ⟨T,hT,HT⟩ := exists_crossoverRankOneReferenceEnergy_tight hδ hδ₁ q W hQ l hW hAspect m
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).const_mul (2*Real.pi*(m:ℝ))
    simpa only [t,crossoverRankOneWindingMean,div_eq_mul_inv,mul_zero,Function.comp_apply] using h
  have hRad : Tendsto (fun n ↦ (L n:ℝ)*r^(k n+1)) atTop (𝓝 0) := by
    have h := hAspect.mul (tendsto_crossoverRadialGeometricWidth k hk hr₀ hr₁)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change ((L n:ℝ)/W n)*(W n*r^(k n+1))=_
    have hWn : W n≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hWn]
  have hRadC := hRad.const_mul C
  rw [mul_zero] at hRadC
  change Tendsto (fun n ↦ (μ n).real {x | ε<‖R n x-(-1:ℂ)^m*Complex.exp z‖}) atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun p hp ↦ Eventually.of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  let M := 4*(T+1)/p
  have hM : 0<M := by unfold M; positivity
  have hTM : T/M<p/4 := by
    apply (div_lt_iff₀ hM).mpr
    have h : p/4*M=T+1 := by unfold M; field_simp [hp.ne'] <;> ring
    linarith only [h]
  let ρ := min ε₀ (η/(4*C*M))
  have hρ : 0<ρ := lt_min hε₀ (by positivity)
  have hρM : C*(ρ*M)≤η/4 := by
    calc
      _ ≤ C*((η/(4*C*M))*M) := by
        gcongr
        exact min_le_right _ _
      _ = _ := by field_simp [hC.ne',hM.ne']
  have hTail := tendsto_measureReal_crossoverRankOneReference_increment_tail L W t w
    hW hA' hP hρ hAsp hw ht
  filter_upwards [hBulk,HT,(tendsto_atTop.1 hl) 2,(tendsto_atTop.1 hk) N,
    hTail.eventually_lt_const (show (0:ℝ)<p/4 by positivity),
    hTailQ.eventually_lt_const (show (0:ℝ)<p/4 by positivity),
    hRadC.eventually_lt_const (show (0:ℝ)<η/4 by positivity)] with n hn hTn hLn hKn hS hQn hRn
  let Bad := {x | ∃ i, ρ < |b n x i| ∨ ρ < |y n x i|}
  let High := {x | M<E n x}
  let Dev := {x | η/2<‖Q n x-z‖}
  have hSub : {x | ε<‖R n x-(-1:ℂ)^m*Complex.exp z‖}⊆Bad∪(High∪Dev) := by
    intro x hx
    by_contra hy
    have hBad : x∉Bad := fun h ↦ hy (Or.inl h)
    have hHigh : E n x≤M := le_of_not_gt (fun h ↦ hy (Or.inr (Or.inl h)))
    have hDev : ‖Q n x-z‖≤η/2 := le_of_not_gt (fun h ↦ hy (Or.inr (Or.inr h)))
    have hSize (i : Fin (L n)) : |b n x i|≤ρ ∧ |y n x i|≤ρ :=
      ⟨le_of_not_gt (fun h ↦ hBad ⟨i,Or.inl h⟩),le_of_not_gt (fun h ↦ hBad ⟨i,Or.inr h⟩)⟩
    have hb : (∑ i, b n x i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero _ _ _ _
    have hy₀ : (∑ i, y n x i)=2*Real.pi*(m:ℝ) := sum_crossoverRankOneReferenceIncrement_winding _ _ _ _
    obtain ⟨e,he,hE⟩ := HD (k n) hKn (l n) (by omega) (a n) hn (b n x) (y n x) m hb hy₀ hρ.le
      (min_le_left _ _) hSize
    change R n x=(-1:ℂ)^m*Complex.exp (Q n x+e) at he
    change ‖e‖≤C*(ρ*E n x+(L n:ℝ)*r^(k n+1)) at hE
    have hEr : ‖e‖<η/2 := by
      calc
        _ ≤ C*(ρ*E n x+(L n:ℝ)*r^(k n+1)) := hE
        _ ≤ C*(ρ*M)+C*((L n:ℝ)*r^(k n+1)) := by
          rw [← mul_add]
          gcongr
        _ < _ := by linarith only [hρM,hRn]
    have hNear : dist (Q n x+e) z<η := by
      rw [dist_eq_norm,show Q n x+e-z=(Q n x-z)+e by abel]
      exact (norm_add_le _ _).trans_lt (by linarith only [hDev,hEr])
    have hExp' := hExp hNear
    rw [dist_eq_norm] at hExp'
    change ε<‖R n x-(-1:ℂ)^m*Complex.exp z‖ at hx
    rw [he,← mul_sub,norm_mul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul] at hx
    exact (not_lt_of_ge hx.le) hExp'
  calc
    _ ≤ (μ n).real (Bad∪(High∪Dev)) := measureReal_mono hSub
    _ ≤ (μ n).real Bad+(μ n).real (High∪Dev) := measureReal_union_le Bad (High∪Dev)
    _ ≤ (μ n).real Bad+((μ n).real High+(μ n).real Dev) :=
      add_le_add le_rfl (measureReal_union_le High Dev)
    _ < p := by
      have hH := (hTn M hM).trans_lt hTM
      change (μ n).real Bad<p/4 at hS
      change (μ n).real Dev<p/4 at hQn
      change (μ n).real High<p/4 at hH
      linarith only [hS,hH,hQn,hp]

theorem exists_tendsto_measureReal_crossoverRankOneRegularDeterminant_ratio_tail
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let L (n : ℕ) := l n+1
    let W (n : ℕ) := ((k n+1:ℕ):ℝ)
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (‖a n‖^2) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ z : ℂ, ∀ (m : ℤ) {ε : ℝ}, 0<ε →
      Tendsto (fun n ↦ (Measure.prod (ν n) (ν n)).real
        {x | let b := crossoverRankOneReferenceIncrement (w n) (W n) true x
             let y i := crossoverRankOneReferenceIncrement (w n) (W n) false x i+
               crossoverRankOneWindingMean (L n) m
             let G := ginibreFlatAugmentedSiteEdge (L n) (a n)
             let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean (k n) (a n) y) (a n)
             ε<‖D.det/G.det-(-1:ℂ)^m*Complex.exp z‖}) atTop (𝓝 0) := by
  obtain ⟨c,hc,H⟩ :=
    exists_tendsto_measureReal_crossoverRankOneRegularDeterminant_positive_ratio_tail
      hδ hδ₁ a a₀ ha hA hBulk l k hl hk hAspect
  refine ⟨(Real.log c:ℝ),fun m ε hε ↦ ?_⟩
  rw [← Complex.ofReal_exp,Real.exp_log hc]
  exact H m hε

end NHBandPoisson
