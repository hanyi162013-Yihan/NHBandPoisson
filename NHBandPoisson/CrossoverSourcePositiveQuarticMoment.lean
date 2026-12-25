module

public import NHBandPoisson.CrossoverCriticalQuadraticCutoff
public import NHBandPoisson.GinibreFrameClosedQuartic
public import NHBandPoisson.GinibreFrameTangentQuarticTilt
public import NHBandPoisson.GinibreFrameJacobianTangentPowers

/-! The quadratic positive reference has fixed exponential moments of
the clipped scaled closed-frame quartic throughout the critical regime. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 7200000 in
theorem exists_lintegral_crossoverSourcePositive_quadraticQuartic_le
    {δ H A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 ≤ A) (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {n : ℕ} {q W ε : ℝ},
      0 ≤ q → q ≤ 1-δ → 0 < W → (n+1:ℝ)/W ≤ H → 0 < ε → ε ≤ r →
      (∫⁻ u in ginibreFrameClippingBox (k := k) (n := n) ε,
        ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)))
        ∂ginibreFrameQuadraticTangentMeasure k n q W) ≤ ENNReal.ofReal C := by
  let d := (Fintype.card (GinibreHermitianComponent (k+1)) : ℝ)
  let B := 16*A*d
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨a,L,ha,hL,hQuartic⟩ := exists_integral_exp_ginibreFrameTangentClippedQuartic_le
    hδ hδ' (k+1) (show 0 ≤ 2*B by positivity)
  obtain ⟨J,hJ,hJac⟩ := exists_integral_pow_ginibreFrameJacobianTangent_le_of_ratio_le (H := H) hδ hδ' k 2
  let b := δ/(12*(A+1)*(d+1))
  have hb : 0 < b := by unfold b; positivity
  let C := Real.sqrt J*Real.sqrt (Real.exp (L*(2*B)*H))
  refine ⟨min a (Real.sqrt b),C,lt_min ha (Real.sqrt_pos.mpr hb),by unfold C; positivity,?_⟩
  intro n q W ε hq hBulk hW hh hε hCut
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let E := ginibreFrameClippingBox (k := k) (n := n) ε
  let G (x : U[k+1,n]) := ginibreFrameTangentClippedQuartic ε x
  let f (x : U[k+1,n]) := ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x)
  let g (x : U[k+1,n]) := Real.exp (B*W*G x)
  let p (x : U[k+1,n]) := ENNReal.ofReal
    (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
  have hp : Measurable p := ((measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField).const_mul _).exp.ennreal_ofReal
  have hD : Measurable (fun x : U[k+1,n] ↦ ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)) :=
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal
  have hE : MeasurableSet E := measurableSet_ginibreFrameClippingBox ε
  have hCut₂ : ε^2 ≤ b := (pow_le_pow_left₀ hε.le (hCut.trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hb.le)
  have hAbsorb : 4*A*d*ε^2 ≤ (1-q)/3 := by
    calc
      _ ≤ 4*(A+1)*(d+1)*ε^2 := by gcongr <;> linarith
      _ ≤ 4*(A+1)*(d+1)*b := mul_le_mul_of_nonneg_left hCut₂ (by positivity)
      _ = δ/3 := by unfold b; field_simp; ring
      _ ≤ _ := by linarith only [hBulk]
  have hPoint (x : U[k+1,n]) (hx : x∈E) :
      ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x)*p x ≤ ENNReal.ofReal (f x*g x) := by
    unfold p
    have hz : 0 ≤ ginibreFrameQuadraticLikelihood q W x :=
      mul_nonneg (ginibreFrameDiagonalJacobian_pos _).le (Real.exp_nonneg _)
    rw [← ENNReal.ofReal_mul hz]
    apply ENNReal.ofReal_le_ofReal
    unfold ginibreFrameQuadraticLikelihood
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (ginibreFrameDiagonalJacobian_pos _).le
    have hd' := mul_le_mul_of_nonneg_left (ginibreFrameClosedQuartic_le x hx) (mul_nonneg hA hW.le)
    have hcor := mul_le_mul_of_nonneg_right hAbsorb (show 0 ≤ W*(n+1:ℝ)*ginibreFrameClosedTangentShiftSize x^2 by positivity)
    unfold ginibreFrameQuadraticClosureCost B G
    change A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x) ≤
      A*W*(d*(16*ginibreFrameTangentClippedQuartic ε x+4*ε^2*(n+1:ℝ)*ginibreFrameClosedTangentShiftSize x^2)) at hd'
    nlinarith only [hd',hcor]
  have hJ₂ := hJac hq hBulk hW hh
  have hfgM : Measurable f := measurable_ginibreFrameDiagonalJacobian.comp measurable_ginibreFrameTangentFreeCoordinates
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfgM.aestronglyMeasurable).mpr hJ₂.1
  have hg₁ := hQuartic (n := n) (t := B) hq hBulk hW hε (hCut.trans (min_le_left _ _)) hB (by linarith)
  have hg₂ := hQuartic (n := n) (t := 2*B) hq hBulk hW hε (hCut.trans (min_le_left _ _))
    (show 0 ≤ 2*B by positivity) le_rfl
  have hgSq (x : U[k+1,n]) : (g x)^2 = Real.exp ((2*B)*W*G x) := by
    unfold g
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hgM : AEStronglyMeasurable g μ := hg₁.1.aestronglyMeasurable
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgM).mpr (by simp_rw [hgSq]; exact hg₂.1)
  have hInt : Integrable (fun x ↦ f x*g x) μ := hf.integrable_mul hg
  have hF₀ (x : U[k+1,n]) : 0 ≤ f x := (ginibreFrameDiagonalJacobian_pos _).le
  have hG₀ (x : U[k+1,n]) : 0 ≤ g x := Real.exp_nonneg _
  have hMean : (∫ x, f x*g x ∂μ) ≤ C := by
    have h := integral_mul_norm_le_sqrt_integral_sq hf hg
    simp_rw [fun x ↦ Real.norm_of_nonneg (hF₀ x),fun x ↦ Real.norm_of_nonneg (hG₀ x),hgSq] at h
    refine h.trans (mul_le_mul (Real.sqrt_le_sqrt hJ₂.2) (Real.sqrt_le_sqrt (hg₂.2.trans ?_))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  change (∫⁻ x in E, p x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W x))) ≤ _
  rw [restrict_withDensity hE,lintegral_withDensity_eq_lintegral_mul _ hD hp]
  refine (setLIntegral_mono' hE hPoint).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦ mul_nonneg (hF₀ x) (hG₀ x))]
  exact ENNReal.ofReal_le_ofReal hMean

set_option maxHeartbeats 4200000 in
theorem exists_eventually_lintegral_crossoverSourcePositive_normalizedQuartic_le
    (q : ℕ → ℝ) {q₀ δ τ A : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ)) (hA : 0 ≤ A)
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ ε > 0, ε ≤ r → ∀ᶠ n in atTop,
      (∫⁻ u in ginibreFrameClippingBox ε, ENNReal.ofReal
        (Real.exp (A*W n*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u))) ∂μ n) ≤ ENNReal.ofReal C := by
  intro μ
  let M n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  obtain ⟨r,C,hr,hC,hMom⟩ := exists_lintegral_crossoverSourcePositive_quadraticQuartic_le
    (H := τ+1) hδ hδ' hA k
  obtain ⟨P,hP,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hL W hW hτ hRatio k
  have hPos : 0 < P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff _).mpr hP)
  obtain ⟨m,hm,hmP⟩ := exists_between hPos
  have hM : Tendsto (fun n ↦ (M n).mass) atTop (𝓝 P.mass) := by
    simpa only [M,Function.comp_def,crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  refine ⟨r,(m⁻¹:ℝ≥0)*C,hr,by positivity,?_⟩
  intro ε hε hCut
  filter_upwards [hM.eventually_const_le hmP,hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hn hRN
  change (∫⁻ u in ginibreFrameClippingBox ε, _ ∂((M n).normalize : Measure U[k+1,l n])) ≤ _
  rw [(M n).toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (W n) (hFin n)),
    Measure.restrict_smul,lintegral_smul_measure,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)) (hMom (hq n) (hBulk n) (hW n) hRN hε hCut)

end NHBandPoisson
