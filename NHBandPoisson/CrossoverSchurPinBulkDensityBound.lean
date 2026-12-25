module

public import NHBandPoisson.CrossoverSchurPinBulkTight
public import NHBandPoisson.CrossoverSchurPinBulkTestDensity

/-! Uniform upper bound for the annealed translated density over the
whole pin plane at fixed centered marks. Its off-chart bound is uniform
in the upper entry because the defect estimate uses only the diagonal. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem tendsto_crossoverSchurPinBulk_offChart_varyingPin
    (a : ℕ → ℂ) {q₀ δ η τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1) (hη : 0<η)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (z : ℂ) (v : ℕ → ℂ) :
    Tendsto (fun n ↦ ∫⁻ x in (ginibreFrameClippingBox η)ᶜ, ENNReal.ofReal (Real.exp
      (crossoverSourcePositiveShiftedExponent (W n) (a n) !![z,v n;0,-z] x))
      ∂ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (‖a n‖^2)) atTop (𝓝 0) := by
  let q n := ‖a n‖^2
  let ε n := crossoverSchurPinMicroScale (l n) (W n)
  let B n := |ε n| * ‖z‖
  let T (n : ℕ) : M := !![z,v n;0,-z]
  let C n := ((ε n:ℝ):ℂ) • T n
  have hB₀ : Tendsto B atTop (𝓝 0) := by simpa only [abs_zero,zero_mul] using
    (tendsto_crossoverSchurPinMicroScale l W hWide).abs.mul_const ‖z‖
  have hSmall := ((hB₀.pow 2).const_mul 16).eventually_le_const (by simpa using half_pos hδ : 16*(0:ℝ)^2<δ/2)
  have ht n : (C n).trace=0 := by simp [C,T,Matrix.trace,Fin.sum_univ_two]
  have htri n : (a n • (1:M)+C n).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [C,T,Matrix.add_apply,Matrix.smul_apply]
  have hs n i : ‖C n i i‖≤B n := by fin_cases i <;> simp [C,T,B,smul_eq_mul,Real.norm_eq_abs]
  have h := tendsto_lintegral_crossoverSourcePositiveTranslatedLikelihood_offBox 1 hδ hδ'
    (H:=τ+1) (S:=‖z‖^2) (by positivity) (sq_nonneg _) hη l W hL hWide
    (hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)) a C B (.of_forall ht) (.of_forall htri) (.of_forall hBulk)
    (hSmall.mono (fun n hn ↦ ⟨mul_nonneg (abs_nonneg _) (norm_nonneg _),hs n,hn,
      (crossoverSchurPinMicroScale_mark_sq (l:=l n) (hW n) z).le⟩))
  let m n := ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n) univ
  obtain ⟨c,hc,hM⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ 1 q hq₀ hδ hδ' (fun _ ↦ sq_nonneg _)
    hBulk hQL l W hL hW hWide hτ hRatio
  let d := (ENNReal.ofReal (c/2))⁻¹
  have hd : d≠⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
  let N n := ∫⁻ x in (ginibreFrameClippingBox η)ᶜ, crossoverSourcePositiveTranslatedWeight (W n) (a n) (C n) x
    ∂ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n)
  have hN : Tendsto N atTop (𝓝 0) := by
    apply h.congr
    intro n
    dsimp only [N]
    rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,restrict_withDensity (measurableSet_ginibreFrameClippingBox η).compl,
      lintegral_withDensity_eq_lintegral_mul _ (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp.ennreal_ofReal)
        (measurable_crossoverSourcePositiveTranslatedWeight _ _ _)]
    rfl
  have hh : Tendsto (fun n ↦ d*N n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hd).continuousAt.tendsto.comp hN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh (.of_forall fun _ ↦ zero_le)
  filter_upwards [hM.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))] with n hn
  rw [ginibreFrameNormalizedTrueTangentMeasure,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hn) le_rfl

theorem exists_eventually_crossoverSchurPinBulkTrueDensity_le
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (z : ℂ) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ᶠ n in atTop, ∀ v, crossoverSchurPinBulkTrueDensity (l n) (W n) (a n) z v≤K := by
  classical
  let q n := ‖a n‖^2
  let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
  obtain ⟨A,hA,hUpper⟩ := exists_crossoverSourcePositiveShiftedExponent_gaussian_reserve 1
  obtain ⟨η,C,hη,hC,hSize,hMom⟩ := exists_trueFrame_crossoverSchurPinBulkEnvelope_sq q hA.le hq₀ hδ hδ'
    (fun _ ↦ sq_nonneg _) hBulk hQL l W hL hW hWide hτ hRatio
  let box n := ginibreFrameClippingBox (k:=1) (n:=l n) η
  let T (v : ℂ) : M := !![z,v;0,-z]
  let f (n : ℕ) (v : ℂ) (x : X[l n]) := ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) (T v) x))
  let tail (n : ℕ) (v : ℂ) := ∫⁻ x in (box n)ᶜ, f n v x ∂μ n
  let s (n : ℕ) : ℂ := if h : ∃ v, 1<tail n v then h.choose else 0
  have htail : ∀ᶠ n in atTop, ∀ v, tail n v≤1 := by
    have hh := tendsto_crossoverSchurPinBulk_offChart_varyingPin a hq₀ hδ hδ' hη hBulk hQL l W hL hW hWide hτ hRatio z s
    filter_upwards [hh.eventually_le_const zero_lt_one] with n hn v
    by_contra! hv
    have he : ∃ v, 1<tail n v := ⟨v,hv⟩
    exact (not_lt_of_ge (show tail n (s n)≤1 from hn)) (by simpa only [s,dite_eq_left he] using he.choose_spec)
  refine ⟨ENNReal.ofReal C+1,ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩,?_⟩
  filter_upwards [hMom,htail] with n hn ht v
  have hTrace : (T v).trace=0 := by simp [T,Matrix.trace,Fin.sum_univ_two]
  change (∫⁻ x, f n v x ∂μ n) ≤ _
  rw [← lintegral_add_compl _ (measurableSet_ginibreFrameClippingBox η)]
  apply add_le_add _ (ht v)
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox η) (fun x hx ↦ ?_)).trans hn
  have h := hUpper (W:=(W n:ℝ)) (by exact_mod_cast hW n) (a n) (le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one)
    (T v) hTrace x (hSize n x hx)
  let Q := A*(W n:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let G := crossoverPositivePhysicalFrameAction x/(2*(l n+1:ℝ))
  have hQ : 0≤Q := mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg _)) (ginibreFrameFieldQuartic_nonneg _)
  have hG : 0≤G := div_nonneg (crossoverPositivePhysicalFrameAction_nonneg _) (by positivity)
  change ENNReal.ofReal (Real.exp _) ≤ ENNReal.ofReal (Real.exp (Q+G))^2
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hc := crossoverSourcePositiveFiniteCost_nonneg (Nat.cast_nonneg (W n)) (T v) x
  change _≤ -_/2+Q at h
  norm_num only [Nat.cast_ofNat]
  linarith only [h,hc,hQ,hG]

end NHBandPoisson
