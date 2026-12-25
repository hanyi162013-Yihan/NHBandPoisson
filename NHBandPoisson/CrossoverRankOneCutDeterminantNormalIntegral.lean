module

public import NHBandPoisson.CrossoverRankOneReferenceNormalMoments
public import NHBandPoisson.WeakComplexFirstMoment

/-! The signed determinant and physical normal factor have a
convergent Gaussian integral on the regular chart at fixed winding. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

theorem tendsto_measureReal_crossoverRankOneRegularChartReference_compl
    {δ τ ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hε : 0<ε)
    (a : ℕ → ℂ) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) (m : ℤ) :
    let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
    Tendsto (fun n ↦ (ν n : Measure _).real
      (crossoverRankOneRegularChartReference (l:=l n) ε (k n) (a n) m)ᶜ) atTop (𝓝 0) := by
  intro ν
  let L n := l n+1
  let W (n : ℕ) := ((k n+1:ℕ):ℝ)
  let w₀ (n : ℕ) := crossoverScalarARWeight (‖a n‖^2) (L n)
  let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (w₀ n)
  let t n := crossoverRankOneWindingMean (L n) m
  let A := |τ|+1
  let B := 24/δ^2
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hW : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).const_mul (2*Real.pi*(m:ℝ))
    simpa only [t,crossoverRankOneWindingMean,div_eq_mul_inv,mul_zero,Function.comp_apply] using h
  have hAsp : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n := by
    filter_upwards [hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith),
      hW.eventually_gt_atTop 0] with n hn hWn
    exact (div_le_iff₀ hWn).mp ((le_abs_self ((L n:ℝ)/W n)).trans hn.le)
  have hw : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B := by
    filter_upwards [hBulk] with n hn
    have hq : ‖a n‖^2≤1-δ := by linarith only [hn]
    have h₀ : (∑ j ∈ Finset.range (L n), |w₀ n j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le (sq_nonneg ‖a n‖) hδ hδ₁ hq (Nat.succ_pos _) (Nat.zero_le (L n))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) (w₀ n)).trans
      ((mul_le_mul_of_nonneg_left h₀ (by norm_num)).trans_eq (by unfold B; ring))
  have hTail := tendsto_measureReal_crossoverRankOneReference_increment_tail L W t w
    hW hA hB (half_pos hε) hAsp hw ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards with n
  simp only [ν,crossoverRankOneInnovationLaw]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra he
  apply hx
  intro i
  have hb : |crossoverRankOneReferenceIncrement (w n) (W n) true x i|≤ε/2 :=
    le_of_not_gt fun h ↦ he ⟨i,Or.inl h⟩
  have hy : |crossoverRankOneReferenceIncrement (w n) (W n) false x i+t n|≤ε/2 :=
    le_of_not_gt fun h ↦ he ⟨i,Or.inr h⟩
  change |crossoverRankOneReferenceIncrement (w n) (W n) true x i|+
    |crossoverRankOneReferenceIncrement (w n) (W n) false x i+t n|≤ε
  linarith only [hb,hy]

set_option maxHeartbeats 2400000 in
theorem exists_tendsto_integral_crossoverRankOneCutDeterminantNormal_reference
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1) (hτ : 0≤τ)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
    ∃ ε c : ℝ, 0<ε ∧ 0<c ∧ ∀ m : ℤ,
      let Q := B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))
      let F (p : P×P) := ((-1:ℂ)^m*(c:ℂ))*crossoverSpatialOverlapReadout unitIntervalPathMean p
      Integrable F (Q : Measure (P×P)) ∧
        Tendsto (fun n ↦ ∫ x, crossoverRankOneCutDeterminantNormal (l:=l n) ε (k n) (a n) m x
          ∂(ν n : Measure _)) atTop (𝓝 (∫ p, F p ∂(Q : Measure (P×P)))) := by
  intro B ν
  let A := |τ|+1
  have hA₀ : 0<A := by unfold A; positivity
  obtain ⟨ε,C,K,hε,hC,hK,N,HM⟩ := exists_integral_norm_pow_crossoverRankOneCutDeterminantNormal_le hδ hδ₁ hA₀ 2
  obtain ⟨c,hc,HL⟩ := exists_tendsto_crossoverRankOneFiniteDeterminantNormal_referenceLaw
    hδ hδ₁ a a₀ ha hA hBulk l k hl hk hLen hτ hAspect
  refine ⟨ε,c,hε,hc,?_⟩
  intro m Q F
  let Ω (n : ℕ) := (Fin (l n+1) → ℝ)×(Fin (l n+1) → ℝ)
  let X (n : ℕ) (x : Ω n) :=
    crossoverRankOneFiniteRegularDeterminantRatioReference (k n) (a n) m x*
    crossoverRankOneFiniteNormalFactorReference (k n) (a n) m x
  let Y (n : ℕ) := crossoverRankOneCutDeterminantNormal (l:=l n) ε (k n) (a n) m
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_crossoverRankOneFiniteRegularDeterminantRatioReference (hLen n) _ _ _).mul
      (measurable_crossoverRankOneFiniteNormalFactorReference (hLen n) _ _ _)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverRankOneCutDeterminantNormal (hLen n) _ _ _ _
  have hF : Measurable F := ((continuous_crossoverSpatialOverlapReadout unitIntervalPathMean).const_mul _).measurable
  have hTail (η : ℝ) (hη : 0<η) :
      Tendsto (fun n ↦ (ν n : Measure (Ω n)).real {x | η<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measureReal_crossoverRankOneRegularChartReference_compl hδ hδ₁ hε a
        (Eventually.of_forall hBulk) l k hl hk hAspect m)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards with n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx hy
    have he : Y n x=X n x := by unfold Y crossoverRankOneCutDeterminantNormal; rw [indicator_of_mem hy]
    change η<dist (Y n x) (X n x) at hx
    rw [he,dist_self] at hx
    exact (not_lt_of_ge hη.le) hx
  have hLaw : Tendsto (fun n ↦ (ν n).map (Y n)) atTop (𝓝 (Q.map F)) :=
    tendsto_probabilityMeasure_map_of_coupling_tail ν hX hY (HL m) hTail
  let d := 2*Real.pi*(m:ℝ)
  let K' := K*Real.exp (C*d^2)
  have hM : ∀ᶠ n in atTop, Integrable (fun z : ℂ ↦ ‖z‖^2) ((ν n).map (Y n) : Measure ℂ) ∧
      (∫ z : ℂ, ‖z‖^2 ∂((ν n).map (Y n) : Measure ℂ))≤K' := by
    have hAsp : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)≤A :=
      (hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith)).mono
        (fun _ h ↦ (le_abs_self _).trans h.le)
    filter_upwards [hAsp,(tendsto_atTop.1 hk) N] with n hAn hKn
    obtain ⟨hI,hInt⟩ := HM (k n) hKn (l n) (hLen n) hAn (a n) (hBulk n) m
    have hN₁ : 1≤((l n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (l n))
    have hd : C*((l n+1:ℕ):ℝ)*(crossoverRankOneWindingMean (l n+1) m)^2≤C*d^2 := by
      change C*((l n+1:ℕ):ℝ)*(d/((l n+1:ℕ):ℝ))^2≤C*d^2
      let R := ((l n+1:ℕ):ℝ)
      have hR : 0<R := zero_lt_one.trans_le hN₁
      calc
        C*R*(d/R)^2 = (C*d^2)/R := by field_simp [hR.ne']
        _ ≤ C*d^2 := by
          exact (div_le_iff₀ hR).mpr ((le_mul_of_one_le_right (by positivity) hN₁))
    have hSq : Continuous (fun z : ℂ ↦ ‖z‖^2) := continuous_norm.pow 2
    refine ⟨?_,?_⟩
    · rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hSq.aestronglyMeasurable (hY n).aemeasurable]
      exact hI
    · rw [ProbabilityMeasure.toMeasure_map,integral_map (hY n).aemeasurable hSq.aestronglyMeasurable]
      exact hInt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hK.le)
  obtain ⟨hI,hT⟩ := integrable_and_tendsto_integral_id_complex_of_weak_square_bound hLaw hM
  have he₀ : (∫ z : ℂ, z ∂(Q.map F : Measure ℂ))=∫ p, F p ∂(Q : Measure (P×P)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hF.aemeasurable continuous_id.aestronglyMeasurable
  refine ⟨?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure continuous_id.aestronglyMeasurable hF.aemeasurable] at hI
    exact hI
  · rw [he₀] at hT
    refine hT.congr fun n ↦ ?_
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (hY n).aemeasurable continuous_id.aestronglyMeasurable

end NHBandPoisson
