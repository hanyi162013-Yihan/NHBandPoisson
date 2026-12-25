module

public import NHBandPoisson.CrossoverSourcePositiveDefectTail
public import NHBandPoisson.CrossoverSourcePositiveShiftedTests
public import NHBandPoisson.CrossoverUnclippedLikelihoodTest

/-! The true uncut shifted positive Schur insertion has the same
limiting continuum weight and scalar pressure as its regular chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal NNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k→RingIncrements (l+1))

set_option maxHeartbeats 22000000 in
theorem exists_tendsto_crossoverPositiveTrueShiftedSourceTests (k : ℕ)
    (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (‖a n‖^2) (W n) univ<⊤)
    (T : M[k+1]) (hTrace : T.trace=0) (hUpper : T.IsUpperTriangular) :
    let q n := ‖a n‖^2
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let L n (u : U[k+1,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u) *
      Real.exp (crossoverSourcePositiveShiftedExponent (W n:ℝ) (a n) T u)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧ Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ ψ : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u, (L n u:ℂ)*ψ (Y n u) ∂(μ n : Measure U[k+1,l n])) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            ∫ x, crossoverSourcePositiveContinuumWeight T x*ψ x ∂(Q : Measure X[k+1]))) := by
  intro q μ Y L
  let w n := (W n:ℝ)
  have hw (n : ℕ) : 0<w n := by unfold w; exact_mod_cast hW n
  have hq (n : ℕ) : 0≤q n := sq_nonneg _
  have hq₀' : q₀<1 := by
    have h := le_of_tendsto hQL (Eventually.of_forall hBulk)
    linarith only [h,hδ]
  have ha : ∀ᶠ n in atTop, ‖a n‖≤1 := .of_forall fun n ↦
    le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one
  obtain ⟨r,hr,σ,Q,hσ,hReference,hClip⟩ := exists_tendsto_crossoverPositiveClippedShiftedSourceTests
    q hq₀ hδ hδ' hq hBulk hQL l hL w hw hWide hτ hRatio k hFin T hTrace a ha
  obtain ⟨r',hr',hMom⟩ := exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero
    q hq₀ hδ hδ' hq hBulk hQL l hL w hw hWide hτ hRatio k hFin T hTrace a ha
  let η := min r r'
  have hη : 0<η := lt_min hr hr'
  let A (n : ℕ) : Set U[k+1,l n] := ginibreFrameClippingBox η
  let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-w n*ginibreFrameExactClosedRemainder (q n) u)
  let g (n : ℕ) (u : U[k+1,l n]) := Real.exp (crossoverSourcePositiveShiftedExponent (w n) (a n) T u)
  let b (n : ℕ) (u : U[k+1,l n]) := Real.exp (-crossoverSourcePositiveContinuumCost T (Y n u))
  let M n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (w n) (hFin n)
  let ν n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (w n)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverClosedTangentStatePath _ _
  have hLMeas (n : ℕ) : Measurable (L n) :=
    (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp).mul
      ((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hTrace).exp)
  have hL₀ (n : ℕ) (u : U[k+1,l n]) : 0≤L n u := by unfold L; positivity
  have hFinite : ∀ᶠ n in atTop, (∫⁻ u in A n, ENNReal.ofReal (L n u) ∂(μ n : Measure U[k+1,l n]))<⊤ := by
    filter_upwards [(hMom η hη (min_le_right _ _)).1] with n hn
    have hI : IntegrableOn (L n) (A n) (μ n : Measure U[k+1,l n]) := by
      have hPoint (u : U[k+1,l n]) : ‖L n u‖≤f n u+f n u*|g n u-b n u| := by
        rw [Real.norm_of_nonneg (hL₀ n u)]
        have hb : b n u≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _))
        have hB : g n u≤1+|g n u-b n u| := by linarith only [hb,le_abs_self (g n u-b n u)]
        change f n u*g n u≤_
        exact (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)).trans_eq (by ring)
      exact (hn.1.add hn.2).mono' (hLMeas n).aestronglyMeasurable (ae_of_all _ hPoint)
    exact (lintegral_ofReal_ne_top_iff_integrable (hLMeas n).aestronglyMeasurable
      (ae_of_all _ (hL₀ n))).mpr hI |>.lt_top
  let eps n := (Real.sqrt (w n*(l n+1:ℝ)))⁻¹
  let C n := (eps n:ℂ) • T
  let D := 1+∑ i : Fin (k+1), ‖T i i‖
  let B n := D*eps n
  have hD : 0<D := zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hE₀ (n : ℕ) : 0≤eps n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hScale (n : ℕ) : w n*(l n+1:ℝ)*(eps n)^2=1 := by
    unfold eps
    rw [inv_pow,Real.sq_sqrt (by positivity [hw n]),mul_inv_cancel₀ (by positivity [hw n])]
  have hSz : Tendsto (fun n ↦ w n*(l n+1:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_right (hw n).le ?_) hWide
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hSz)).const_mul D
    simpa only [B,eps,Function.comp_def,mul_zero] using h
  have hB (n : ℕ) (i : Fin (k+1)) : ‖C n i i‖≤B n := by
    unfold C B
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hE₀ n)]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (T j j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)) (hE₀ n)
  have hTri (n : ℕ) : (a n • (1:M[k+1])+C n).IsUpperTriangular := by
    intro i j hij
    have h := hUpper hij
    have hij' : i ≠ j := (show j < i from hij).ne'
    have hI : (1:M[k+1]) i j=0 := Matrix.one_apply_ne hij'
    simp [C,Matrix.add_apply,Matrix.smul_apply,hI,h]
  have hTail := tendsto_lintegral_crossoverSourcePositiveTranslatedLikelihood_offBox k hδ hδ'
    (H := τ+1) (S := D^2) (by positivity) (sq_nonneg D) hη l W hL hWide
    (hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)) a C B
    (.of_forall fun n ↦ by simp [C,Matrix.trace_smul,hTrace]) (.of_forall hTri) (.of_forall hBulk) (by
      have hBs := ((hB0.pow 2).const_mul (16:ℝ)).eventually_le_const
        (by norm_num; exact hδ : 16*(0:ℝ)^2<δ/2)
      filter_upwards [hBs] with n hn
      refine ⟨mul_nonneg hD.le (hE₀ n),hB n,hn,?_⟩
      change w n*(l n+1:ℝ)*(D*eps n)^2≤D^2
      rw [show w n*(l n+1:ℝ)*(D*eps n)^2=D^2*(w n*(l n+1:ℝ)*(eps n)^2) by ring,hScale,mul_one])
  have hOff : Tendsto (fun n ↦ ∫⁻ u in (A n)ᶜ, ENNReal.ofReal (L n u) ∂ν n) atTop (𝓝 0) := by
    have he (n : ℕ) (u : U[k+1,l n]) : ENNReal.ofReal (L n u) =
        ENNReal.ofReal (f n u)*crossoverSourcePositiveTranslatedWeight (W n) (a n) (C n) u := by
      unfold L f crossoverSourcePositiveTranslatedWeight crossoverSourcePositiveShiftedExponent w C eps
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simpa only [he,A,ν,f,w] using hTail
  obtain ⟨P,hP,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀' hδ hδ'
    hq hBulk hQL l hL w hw hτ hRatio k
  have hMass : Tendsto (fun n ↦ (M n).mass) atTop (𝓝 P.mass) := by
    simpa only [Function.comp_def,crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  have hPos : 0<P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨c,hc,hcP⟩ := exists_between hPos
  have hOff' : Tendsto (fun n ↦ ∫⁻ u in (A n)ᶜ, ENNReal.ofReal (L n u) ∂(μ n : Measure U[k+1,l n])) atTop (𝓝 0) := by
    let D₀ : ℝ≥0∞ := (↑(c⁻¹) : ℝ≥0∞)
    have hU := (ENNReal.continuous_const_mul (a := D₀) ENNReal.coe_ne_top).continuousAt.tendsto.comp hOff
    have hLim : Tendsto (fun n ↦ D₀*(∫⁻ u in (A n)ᶜ, ENNReal.ofReal (L n u) ∂ν n)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def,mul_zero] using hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass.eventually_const_le hcP] with n hn
    change (∫⁻ u in (A n)ᶜ, ENNReal.ofReal (L n u) ∂((M n).normalize : Measure _))≤_
    rw [(M n).toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (w n) (hFin n)),
      Measure.restrict_smul,lintegral_smul_measure]
    change (↑((M n).mass⁻¹):ℝ≥0∞)*(∫⁻ u in (A n)ᶜ, ENNReal.ofReal (L n u) ∂ν n)≤_
    exact mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hc hn)) le_rfl
  refine ⟨σ,Q,hσ,hReference,fun ψ ↦ ?_⟩
  apply tendsto_crossoverUnclippedLikelihoodTest (fun n ↦ (μ n : Measure U[k+1,l n])) Y L hY hLMeas hL₀
    A (fun _ ↦ measurableSet_ginibreFrameClippingBox η) hFinite hOff' ψ
  simpa only [L,Complex.ofReal_mul] using hClip η hη (min_le_left _ _) ψ

end NHBandPoisson
