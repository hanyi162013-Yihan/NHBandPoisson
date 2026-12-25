module

public import NHBandPoisson.CrossoverQuadraticFrameTaylorLimit
public import NHBandPoisson.GinibreFrameQuadraticRemainderTransfer

/-! The clipping box captures the normalized quadratic reference at
any finite critical ratio. The exact likelihood on the box has a
bounded moment of every fixed order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 512 in
theorem tendsto_measureReal_crossoverQuadraticClippingBox_compl
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1 : ℝ)/W n) atTop (𝓝 τ)) (k : ℕ)
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
        Measure U[k,l n]).real (ginibreFrameClippingBox ε)ᶜ) atTop (𝓝 0) := by
  let A n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  let μ n := ((A n).normalize : Measure U[k,l n])
  obtain ⟨P,hP,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀' hδ hδ'
    hq hBulk hQL l hL W hW hτ hRatio k
  have hPos : 0 < P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨m,hm,hmP⟩ := exists_between hPos
  have hMass : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 P.mass) := by
    simpa only [Function.comp_def, crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  obtain ⟨D,hD,hBound⟩ := exists_lintegral_crossoverQuadraticClosedFramePairFifth_le
    (H := τ+1) hδ hδ' k
  let C : ℝ≥0∞ := (↑(m⁻¹) : ℝ≥0∞) * D
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hD
  let K := GinibreHermitianComponent (k+1)
  let T (a : K) := (ginibreHermitianTangentComponentLinear a).toContinuousLinearMap
  let B := 1 + ∑ a : K, ‖T a‖
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let t := ε/B
  have ht : 0 < t := div_pos hε hB
  have hUpper : Tendsto (fun n ↦ (C.toReal/t^5) * (((l n+1:ℝ)/W n)*(W n)⁻¹)) atTop (𝓝 0) := by
    have h := (hRatio.mul (tendsto_inv_atTop_zero.comp hWide)).const_mul (C.toReal/t^5)
    simpa only [mul_zero,Function.comp_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hMass.eventually_const_le hmP,hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one),
    hWide.eventually_ge_atTop 1] with n hn hRn hWn
  let s := Real.sqrt (W n)
  have hs : 0 < s := Real.sqrt_pos.mpr (hW n)
  let f (i : Fin (l n+1)) (x : U[k,l n]) := ‖s • ginibreFrameClosedTangentField x i‖
  let S (i : Fin (l n+1)) := {x : U[k,l n] | s*t < f i x}
  have hOff : (ginibreFrameClippingBox (k := k) (n := l n) ε)ᶜ ⊆ ⋃ i, S i := by
    intro x hx
    by_contra hb
    apply hx
    intro i a
    have hi : f i x ≤ s*t := le_of_not_gt fun hz ↦ hb (mem_iUnion.mpr ⟨i,hz⟩)
    rw [show f i x = s * ‖ginibreFrameClosedTangentField x i‖ by
      simp [f,norm_smul,Real.norm_of_nonneg hs.le]] at hi
    have hX : ‖ginibreFrameClosedTangentField x i‖ ≤ t := le_of_mul_le_mul_left hi hs
    have hTa : ‖T a‖ ≤ B := (Finset.single_le_sum (fun b _ ↦ norm_nonneg (T b)) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
    change ‖T a (ginibreFrameClosedTangentField x i)‖ ≤ ε
    exact ((T a).le_opNorm _).trans ((mul_le_mul hTa hX (norm_nonneg _) hB.le).trans_eq
      (mul_div_cancel₀ _ hB.ne'))
  have hTail (i : Fin (l n+1)) : (μ n).real (S i) ≤ C.toReal / (s*t)^5 := by
    let g (x : U[k,l n]) := ENNReal.ofReal (f i x ^ 5)
    have hF : Measurable (fun x : U[k,l n] ↦ s • ginibreFrameClosedTangentField x i) :=
      (continuous_const_smul s).measurable.comp
        ((measurable_pi_apply i).comp measurable_ginibreFrameClosedTangentField)
    have hG : Measurable g := ((continuous_norm.measurable.comp hF).pow_const 5).ennreal_ofReal
    have hI : (∫⁻ x, g x ∂μ n) ≤ C := by
      have ht' := hBound (l n) (hq n) (hBulk n) (hW n) hRn i i
      have hA := (A n).toMeasure_normalize_eq_of_nonzero
        (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (W n) (hFin n))
      change (∫⁻ x, g x ∂((A n).normalize : Measure _)) ≤ C
      rw [hA,lintegral_smul_measure]
      change (↑((A n).mass⁻¹) : ℝ≥0∞) * (∫⁻ x, g x ∂ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)) ≤ C
      refine mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)) ?_
      refine (lintegral_mono (g := fun x : U[k,l n] ↦ ENNReal.ofReal
        (‖(s • ginibreFrameClosedTangentField x i,s • ginibreFrameClosedTangentField x i)‖^5))
        fun x ↦ ?_).trans ht'
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (norm_fst_le (s • ginibreFrameClosedTangentField x i,s • ginibreFrameClosedTangentField x i)) 5)
    let a := ENNReal.ofReal ((s*t)^5)
    have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos hs ht) _)).ne'
    have hSet : S i ⊆ {x | a ≤ g x} := fun x hx ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_pos hs ht).le (le_of_lt hx) _)
    have hMark : (μ n) {x | a ≤ g x} ≤ (∫⁻ x, g x ∂μ n) / a :=
      meas_ge_le_lintegral_div hG.aemeasurable ha ENNReal.ofReal_ne_top
    have hQuot : (∫⁻ x, g x ∂μ n) / a ≤ C/a := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul' hI le_rfl
    have h : (μ n) (S i) ≤ C/a := (measure_mono (μ := μ n) hSet).trans (hMark.trans hQuot)
    change ((μ n) (S i)).toReal ≤ _
    exact (ENNReal.toReal_mono (ENNReal.div_ne_top hC ha) h).trans_eq (by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hs.le ht.le) _)])
  have hPow : (W n)^2*t^5 ≤ (s*t)^5 := by
    have hS : 1 ≤ s := by dsimp [s]; simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hWn
    rw [mul_pow, show s^5 = (s^2)^2*s by ring, Real.sq_sqrt (hW n).le]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hS) (pow_nonneg ht.le _)
  change (μ n).real _ ≤ _
  calc
    _ ≤ (μ n).real (⋃ i, S i) := measureReal_mono hOff (measure_ne_top _ _)
    _ ≤ ∑ i, (μ n).real (S i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin (l n+1), C.toReal / ((W n)^2*t^5) := Finset.sum_le_sum fun i _ ↦
      (hTail i).trans (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) hPow)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 512 in
theorem exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1 : ℝ)/W n) atTop (𝓝 τ)) (k : ℕ) (p : ℝ)
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox (k := k) (n := l n) ε,
        ENNReal.ofReal (Real.exp (-p*W n*ginibreFrameExactClosedRemainder (q n) x))
          ∂((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
            Measure U[k,l n])) ≤ ENNReal.ofReal C := by
  obtain ⟨ε₀,C,hε₀,hC,hBound⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    (H := τ+1) hδ hδ' k p
  obtain ⟨P,hP,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀' hδ hδ'
    hq hBulk hQL l hL W hW hτ hRatio k
  let A n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  have hPos : 0 < P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨m,hm,hmP⟩ := exists_between hPos
  have hMass : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 P.mass) := by
    simpa only [Function.comp_def, crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  refine ⟨ε₀,(m⁻¹:ℝ≥0)*C,hε₀,by positivity,?_⟩
  intro ε hε hCut
  filter_upwards [hMass.eventually_const_le hmP,hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one),
    hL.eventually_ge_atTop 2] with n hn hRn hLn
  have h := hBound (by omega : 3≤l n+1) (hq n) (hBulk n) (hW n) hε hCut hRn
  rw [(A n).toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n)
    (q n) (W n) (hFin n)),Measure.restrict_smul,lintegral_smul_measure,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)) h

end NHBandPoisson
