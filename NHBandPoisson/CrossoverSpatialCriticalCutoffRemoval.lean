module

public import NHBandPoisson.CrossoverSpatialRegularCutoffRemoval

/-! A common shrinking schedule for the two sources leaves an
arbitrarily small exact regular comparison error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 12500000 in
theorem exists_eventually_crossoverSpatialRegularPinDifferenceStrictMass_le (k : ℕ)
    {γ K B₀ D₀ : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀) (hD₀ : 0 ≤ D₀)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B₀ ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)-a n i • (1:M[k])) ≤ D₀) ∧
      ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)) ≤ D₀)
    (V : (n : ℕ) → X[k,l n] → N[k,l n]) (hVm : ∀ n, Measurable (V n))
    (hV : ∀ᶠ n in atTop, ∀ x,
      let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (V n x)ᴴ*(V n x) = 1 ∧ (V n x)*(V n x)ᴴ+U*Uᴴ = 1)
    {p : ℝ} (hp : 0 < p) :
    let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (j : F[k]) := (ε n:ℂ)*ξ n j
    ∃ r₀ r q : ℕ → ℝ, (∀ n, 0 < r₀ n ∧ 0 < r n ∧ 0 < q n) ∧
      Tendsto (fun n ↦ crossoverSpatialExceptionMass k (l n) (W n) (V n) (z n) (a n)
        (ε n) (r₀ n) (r n) (q n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ crossoverSpatialExceptionMass k (l n) (W n) (V n) (z n) 0
        (ε n) (r₀ n) (r n) (q n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (∫⁻ x in (crossoverSpatialPositiveDefectDomain (r₀ n))ᶜ,
        crossoverSpatialPhysicalRegularPinDifferenceStrictMass k (l n) (W n) x
          (V n x) (ξ n) (a n) (r n) (q n) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ ENNReal.ofReal p := by
  intro ε z
  let D (n : ℕ) := Matrix.diagonal (ξ n)
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let a₀ (n : ℕ) : J[l n] → ℂ := 0
  let δ := p/5
  have hδ : 0 < δ := by unfold δ; linarith
  have hScale (n : ℕ) : Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 := by
    refine ⟨?_,?_⟩
    · ext i j
      by_cases hij : i = j
      · subst j
        simp [z,D,Matrix.smul_apply,smul_eq_mul]
      · simp [D,Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply]
    · have hWide : 0 < (l n+1:ℝ)*W n := mul_pos (by positivity) (Nat.cast_pos.mpr (hWpos n))
      unfold ε
      rw [inv_pow,Real.sq_sqrt hWide.le,mul_comm (W n:ℝ),mul_inv_cancel₀ hWide.ne']
  have hSrc : ∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀) :=
    hSource.mono fun n h ↦ ⟨(hScale n).1,(hScale n).2,h.2.1,h.2.2.1⟩
  have hZero : ∀ᶠ n in atTop, (∀ i, ‖a₀ n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (D n-a₀ n i • (1:M[k])) ≤ D₀) :=
    hSource.mono fun n h ↦ ⟨(fun i ↦ by simpa [a₀] using hK),fun i ↦ by simpa [a₀,D] using h.2.2.2⟩
  have hSrc₀ : ∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧ (∀ i, ‖a₀ n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (D n-a₀ n i • (1:M[k])) ≤ D₀) :=
    hZero.mono fun n h ↦ ⟨(hScale n).1,(hScale n).2,h.1,h.2⟩
  obtain ⟨β₁,r₁,q₁,hβ₁,hr₁,hq₁,C,hC,HStrict⟩ := exists_eventually_crossoverSpatialCriticalRegularStrictTail_le
    k (A₀:=K) hD₀ hγ l W hl hW hWpos hRatio
  obtain ⟨β₂,r₂,q₂,hβ₂,hr₂,hq₂,HHeight⟩ := exists_eventually_crossoverSpatialCriticalRegularHeightTail_le
    k (A₀:=K) hD₀ hγ l W hl hW hWpos hRatio
  obtain ⟨H,hH,HHeightBound⟩ := HHeight δ hδ
  have hOne : ∀ᶠ n in atTop, (∫⁻ _ in (ginibreFrameClippingBox β₁ : Set X[k,l n]), (1:ℝ≥0∞)^2 ∂μ n) ≤ 1 := by
    refine .of_forall fun n ↦ ?_
    rw [one_pow,lintegral_one,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)
  have hStrictA := HStrict z D a ε hSrc V (hV.mono fun _ h x _ ↦ h x) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) ENNReal.one_ne_top hOne
  have hStrict₀ := HStrict z D a₀ ε hSrc₀ V (hV.mono fun _ h x _ ↦ h x) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) ENNReal.one_ne_top hOne
  have hHeightA := HHeightBound z D a ε hSrc V (hV.mono fun _ h x _ ↦ h x)
  have hHeight₀ := HHeightBound z D a₀ ε hSrc₀ V (hV.mono fun _ h x _ ↦ h x)
  have hDecay : Tendsto (fun s : ℝ ↦ C * ENNReal.ofReal (Real.exp (-s/5))) atTop (𝓝 0) := by
    have hBottom : Tendsto (fun s : ℝ ↦ -s/5) atTop atBot := by
      simpa only [Function.comp_def,id_eq,neg_div] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (show (0:ℝ) < 5 by norm_num))
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hBottom)
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hC)
  obtain ⟨s,hs,hsSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hDecay.eventually_le_const (ENNReal.ofReal_pos.mpr hδ))).exists
  let b := (Real.sqrt (k+1:ℝ)*H^2)*Real.sqrt s
  have hb : 0 ≤ b := by unfold b; positivity
  have hbEnergy : (b/(Real.sqrt (k+1:ℝ)*H^2))^2 = s := by
    rw [show b/(Real.sqrt (k+1:ℝ)*H^2) = Real.sqrt s from by
      unfold b
      exact mul_div_cancel_left₀ _ (show Real.sqrt (k+1:ℝ)*H^2 ≠ 0 by positivity),Real.sq_sqrt hs.le]
  let B := (k+1:ℝ)*max B₀ b
  have hBB : B₀ ≤ B := by
    unfold B
    exact (le_max_left _ _).trans (le_mul_of_one_le_left (hB₀.trans (le_max_left _ _)) (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  have hScaledSrc : ∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • Matrix.diagonal (ξ n) ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧ ‖Matrix.diagonal (ξ n)‖ ≤ B ∧
      (∀ i, ‖a n i‖ ≤ K) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀) :=
    hSource.mono fun n hn ↦ ⟨(hScale n).1,(hScale n).2,hn.1.trans hBB,hn.2.1,hn.2.2.1⟩
  obtain ⟨r₀,r,q,hR,hr,hq,hClip,hEx,hEx₀,c,hc,hBound⟩ :=
    exists_crossoverSpatialShrinkingCutoffComparison_pair k hγ hH hK (hB₀.trans hBB) hD₀
      (lt_min hβ₁ hβ₂) l W hl hW hWpos hRatio z ξ a ε hScaledSrc a₀ hZero V hV
  refine ⟨r₀,r,q,hR,hEx,hEx₀,?_⟩
  let S (n : ℕ) := (crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) (r₀ n))ᶜ
  let E (n : ℕ) := crossoverSpatialRetainedHeightDomain (k:=k) (l:=l n) (r₀ n) H
  let Bad (n : ℕ) := S n \ E n
  have hCompact := tendsto_crossoverSpatialPhysicalCompactPinDifferenceMass k l W E V (.of_forall hVm)
    ξ a r q c hc (b:=b) (by
      filter_upwards [hSource,hBound] with n hSrc hn
      intro u hu
      apply hn (fun _ ↦ schurFlagUpperOfSpectral (ξ n) u)
      intro x hx
      exact ⟨(norm_schurFlagUpperOfSpectral_le k (ξ n) u).trans
        (mul_le_mul_of_nonneg_left (max_le_max hSrc.1 (mem_closedBall_zero_iff.mp hu)) (by positivity)),
        trace_schurFlagUpperOfSpectral k (ξ n) u⟩)
  filter_upwards [hCompact.eventually_le_const (ENNReal.ofReal_pos.mpr hδ),
    hStrictA,hStrict₀,hHeightA,hHeight₀,
    hr.eventually_le_const (lt_min hr₁ hr₂),hq.eventually_le_const (lt_min hq₁ hq₂)]
    with n hcN hTA hT₀ hHA hH₀ hrN hqN
  have hE (x : X[k,l n]) (hx : x ∈ E n) :
      x ∈ ginibreFrameClippingBox β₁ := fun i hj ↦ ((hClip n hx.1) i hj).trans (min_le_left _ _)
  have hBad (x : X[k,l n]) (hx : x ∈ Bad n) : x ∈ ginibreFrameClippingBox β₂ ∩
      {x | ∃ i, H < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖} := by
    refine ⟨(fun i hj ↦ ((hClip n hx.1) i hj).trans (min_le_right _ _)),?_⟩
    have hNo : ¬ ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H :=
      fun h ↦ hx.2 ⟨hx.1,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp hNo
    exact ⟨i,lt_of_not_ge hi⟩
  let f (source : J[l n] → ℂ) (R Q t : ℝ) (x : X[k,l n]) :=
    crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (V n x) (z n) source (ε n) R Q t
  have hStrict (source : J[l n] → ℂ)
      (hT : (∫⁻ x in ginibreFrameClippingBox β₁, f source r₁ q₁ s x ∂μ n)
        ≤ C * ENNReal.ofReal (Real.exp (-s/5))) :
      (∫⁻ x in E n, f source (r n) (q n) s x ∂μ n) ≤ ENNReal.ofReal δ :=
    ((lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularStrictMass_mono x (V n x)
      (z n) source (ε n) (hrN.trans (min_le_left _ _)) (hqN.trans (min_le_left _ _)) le_rfl).trans
        (lintegral_mono_set fun x hx ↦ hE x hx)).trans (hT.trans hsSmall)
  have hHeight (source : J[l n] → ℂ)
      (hT : (∫⁻ x in ginibreFrameClippingBox β₂ ∩ {x |
        ∃ i, H < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖},
        f source r₂ q₂ 0 x ∂μ n) ≤ ENNReal.ofReal δ) :
      (∫⁻ x in Bad n, f source (r n) (q n) 0 x ∂μ n) ≤ ENNReal.ofReal δ :=
    ((lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularStrictMass_mono x (V n x)
      (z n) source (ε n) (hrN.trans (min_le_right _ _)) (hqN.trans (min_le_right _ _)) le_rfl).trans
        (lintegral_mono_set fun x hx ↦ hBad x hx)).trans hT
  have hAll := crossoverSpatialPhysicalRegularPinDifferenceStrictMass_lintegral_le k (l n) (W n)
    (hWpos n) (V n) (hVm n) (ξ n) (a n) (r₀ n) (r n) (q n) hH hb
  dsimp only at hAll
  rw [hbEnergy] at hAll
  have hT := add_le_add
    (hStrict (a n) (by simpa only [one_mul,ENNReal.one_rpow,mul_one] using hTA s))
    (hStrict (a₀ n) (by simpa only [one_mul,ENNReal.one_rpow,mul_one] using hT₀ s))
  have hH' := add_le_add (hHeight (a n) (hHA 0 le_rfl)) (hHeight (a₀ n) (hH₀ 0 le_rfl))
  refine hAll.trans ((add_le_add (add_le_add hcN hT) hH').trans_eq ?_)
  rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add hδ.le (by positivity : 0 ≤ δ+δ),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ δ+(δ+δ)) (by positivity : 0 ≤ δ+δ)]
  congr 1
  unfold δ
  ring

end NHBandPoisson
