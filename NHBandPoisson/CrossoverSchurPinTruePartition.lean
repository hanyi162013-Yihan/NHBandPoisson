module

public import NHBandPoisson.CrossoverPositiveSourceUnitaryLimit
public import NHBandPoisson.CrossoverSchurPinOrbitalContinuum

/-! The actual limiting frame law has an integrable full-plane Schur pin
mass. Its Gaussian mark envelope holds without an extra random rotation. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))

theorem continuous_crossoverSourcePositiveContinuumCost_uncurry (k : ℕ) :
    Continuous (fun p : Matrix (Fin k) (Fin k) ℂ × X[k] ↦ crossoverSourcePositiveContinuumCost p.1 p.2) := by
  let B := Matrix (Fin k) (Fin k) ℂ
  let P := B × X[k]
  have h : Continuous (fun p : P ↦ crossoverSourcePositiveStateTrace p.1 p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let G (s : P × unitInterval) := crossoverSourcePositiveStateGram s.1.2 s.2
    have hG : Continuous G := ((continuous_crossoverSourcePositiveStateGram k).comp
      (continuous_snd.comp continuous_fst)).eval continuous_snd
    have hi : Continuous (fun s : P × unitInterval ↦ (G s)⁻¹) := by
      apply continuous_iff_continuousAt.mpr
      intro s
      apply ContinuousAt.comp _ hG.continuousAt
      apply continuousAt_matrix_inv
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (crossoverSourcePositiveStateGram_posDef s.1.2 s.2).det_pos.ne'
    have hT : Continuous (fun s : P × unitInterval ↦ s.1.1) := continuous_fst.comp continuous_fst
    exact (((hT.matrix_conjTranspose.matrix_mul hG).matrix_mul hT).matrix_mul hi).matrix_trace
  exact Complex.continuous_re.comp (continuous_crossoverSourcePathIntegral.comp h)

theorem lintegral_eq_common_unitary_average {A B D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (ν : Measure B) [SFinite ν]
    (μ : Measure D) [SFinite μ] (V : B × D → ℝ≥0∞)
    (H : (A × B) × D → ℝ≥0∞) (hh : Measurable H)
    (hi : ∀ a b, (∫⁻ x, H ((a,b),x) ∂μ) = ∫⁻ x, V (b,x) ∂μ) :
    (∫⁻ b, ∫⁻ x, V (b,x) ∂μ ∂ν) = ∫⁻ x, ∫⁻ a, ∫⁻ b, H ((a,b),x) ∂ν ∂ρ ∂μ := by
  calc
    _ = ∫⁻ p, ∫⁻ x, H (p,x) ∂μ ∂ρ.prod ν := by
      rw [lintegral_prod _ hh.lintegral_prod_right'.aemeasurable]
      simp_rw [hi]
      rw [lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ x, ∫⁻ p, H (p,x) ∂ρ.prod ν ∂μ := lintegral_lintegral_swap hh.aemeasurable
    _ = _ := lintegral_congr (fun x ↦ lintegral_prod (fun p ↦ H (p,x))
      (hh.comp (measurable_id.prodMk measurable_const)).aemeasurable)

set_option maxHeartbeats 2500000 in
theorem integrable_crossoverSchurPinPathMass_of_unitary
    (Q : ProbabilityMeasure X[2])
    (hQ : ∀ (u : U) (T : M), (∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost
      (u.valᴴ*T*u.val) x)) ∂(Q:Measure X[2])) = ∫⁻ x, ENNReal.ofReal (Real.exp
      (-crossoverSourcePositiveContinuumCost T x)) ∂(Q:Measure X[2]))
    (z w : ℂ) :
    Integrable (crossoverSchurPinPathMass z w) (Q:Measure X[2]) ∧
      0 < (∫ x, crossoverSchurPinPathMass z w x ∂(Q:Measure X[2])) ∧
      (∫ x, crossoverSchurPinPathMass z w x ∂(Q:Measure X[2])) ≤
        Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w)) := by
  let μ := (Q:Measure X[2])
  let C := Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w))
  let F (T : M) (x : X[2]) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost T x))
  let T (v : ℂ) : M := !![z,v;0,w]
  let H (p : (U × ℂ) × X[2]) := F (crossoverSchurPinRotatedSource p.1.1 z w p.1.2) p.2
  let P := crossoverSchurPinPathMass z w
  have hF : Measurable (fun p : M × X[2] ↦ F p.1 p.2) :=
    (continuous_crossoverSourcePositiveContinuumCost_uncurry 2).neg.rexp.measurable.ennreal_ofReal
  have hR : Measurable (fun p : (U × ℂ) × X[2] ↦ crossoverSchurPinRotatedSource p.1.1 z w p.1.2) :=
    (continuous_crossoverSchurPinRotatedSource z w).measurable.comp measurable_fst
  have hpR : Measurable (fun p : (U × ℂ) × X[2] ↦ (crossoverSchurPinRotatedSource p.1.1 z w p.1.2,p.2)) :=
    hR.prodMk measurable_snd
  have hH : Measurable H := by
    change Measurable ((fun p : M × X[2] ↦ F p.1 p.2) ∘
      (fun p : (U × ℂ) × X[2] ↦ (crossoverSchurPinRotatedSource p.1.1 z w p.1.2,p.2)))
    exact Measurable.comp (g:=fun p : M × X[2] ↦ F p.1 p.2)
      (f:=fun p : (U × ℂ) × X[2] ↦ (crossoverSchurPinRotatedSource p.1.1 z w p.1.2,p.2)) hF hpR
  have hT : Continuous T := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have hV : Measurable (fun p : ℂ × X[2] ↦ F (T p.1) p.2) :=
    Measurable.comp (g:=fun p : M × X[2] ↦ F p.1 p.2) (f:=fun p : ℂ × X[2] ↦ (T p.1,p.2)) hF
      ((hT.measurable.comp measurable_fst).prodMk measurable_snd)
  have hPin x : ENNReal.ofReal (P x) = ∫⁻ v, F (T v) x :=
    ofReal_integral_eq_lintegral_ofReal (crossoverSchurPinHasSquare.regular (crossoverSchurPinHasSquare_continuum z w x)).2
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hB : (∫⁻ x, ENNReal.ofReal (P x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, ∫⁻ v, F (T v) x ∂volume ∂μ := lintegral_congr hPin
      _ = ∫⁻ v, ∫⁻ x, F (T v) x ∂μ := (lintegral_lintegral_swap (f:=fun v x ↦ F (T v) x) hV.aemeasurable).symm
      _ = ∫⁻ x, ∫⁻ u, ∫⁻ v, H ((u,v),x) ∂volume ∂complexUnitaryHaar I ∂μ :=
        lintegral_eq_common_unitary_average (complexUnitaryHaar I) volume (Q:Measure X[2])
          (fun p ↦ F (T p.1) p.2) H hH (fun u v ↦ hQ u (T v))
      _ ≤ ∫⁻ _x, ENNReal.ofReal C ∂μ := lintegral_mono (fun x ↦ lintegral_haar_pin_crossoverSourcePositiveContinuumCost x z w)
      _ = _ := by simp [μ]
  have hP : Measurable P := (continuous_crossoverSchurPinPathMass z w).measurable
  have hpos (x : X[2]) : 0 < P x := crossoverSchurPinPathMass_pos z w x
  obtain ⟨hi,hle⟩ := integrable_nonneg_le_toReal_of_lintegral_ofReal_le hP (fun x ↦ (hpos x).le)
    ENNReal.ofReal_ne_top hB
  refine ⟨hi,?_,hle.trans_eq (ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (Real.exp_nonneg _)))⟩
  have hS : Function.support P = univ := eq_univ_of_forall (fun x ↦ (hpos x).ne')
  exact (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hi).mpr (by rw [hS,measure_univ]; exact zero_lt_one)

theorem integrable_crossoverSchurPinPathMass_of_limit
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (Q : ProbabilityMeasure X[2])
    (hQ : let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n)
            (by exact_mod_cast hW n : 0 < (W n:ℝ))
          Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize).map
            (crossoverClosedTangentStatePath 2 (l n))) atTop (𝓝 Q))
    (z w : ℂ) :
    Integrable (crossoverSchurPinPathMass z w) (Q:Measure X[2]) ∧
      0 < (∫ x, crossoverSchurPinPathMass z w x ∂(Q:Measure X[2])) ∧
      (∫ x, crossoverSchurPinPathMass z w x ∂(Q:Measure X[2])) ≤
        Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w)) :=
  integrable_crossoverSchurPinPathMass_of_unitary Q
    (lintegral_crossoverSourcePositiveContinuumCost_unitary_of_limit (k:=1) q hq₀ hδ hδ' hq hBulk hQL
      l W hL hW hWide hτ hRatio Q hQ) z w

end NHBandPoisson
