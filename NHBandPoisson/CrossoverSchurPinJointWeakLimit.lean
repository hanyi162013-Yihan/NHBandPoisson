module

public import NHBandPoisson.CrossoverSchurPinSampler
public import NHBandPoisson.CrossoverPositiveFramePathLaw
public import NHBandPoisson.GaussianCoordinateCharacteristic

/-! Joint weak limit of the normalized true positive frame path and its
microscopic rank-two upper Schur variable at positive aspect ratio. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal NNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => (C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ))
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem integral_crossoverSchurPinJointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Ω → ℂ → ℝ) (h : ∀ x, CrossoverSchurPinHasSquare (E x))
    (hm : ∀ i, Measurable (fun x ↦ E x (crossoverSchurPinProbe i)))
    (f : Ω × ℂ → ℂ) (hf : Measurable f) {B : ℝ} (hB : ∀ q, ‖f q‖ ≤ B) :
    (∫ q, f q ∂crossoverSchurPinJointLaw μ E) = ∫ x, (∫ u, f (x,u) ∂crossoverSchurPinLaw (E x)) ∂μ := by
  let d (q : Ω × ℂ) := ENNReal.ofReal (crossoverSchurPinDensity (E q.1) q.2)
  have hd : Measurable d := (measurable_crossoverSchurPinDensity_uncurry E h hm).ennreal_ofReal
  let : IsFiniteMeasure (crossoverSchurPinJointLaw μ E) :=
    ⟨(crossoverSchurPinJointLaw_univ μ E h hm).trans_lt (measure_lt_top _ _)⟩
  have hI : Integrable f (crossoverSchurPinJointLaw μ E) :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hProd := (integrable_withDensity_iff_integrable_smul' hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hI
  rw [crossoverSchurPinJointLaw,integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),integral_prod _ hProd]
  congr 1
  funext x
  exact (integral_withDensity_eq_integral_toReal_smul (hd.comp (measurable_const.prodMk measurable_id))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun u ↦ f (x,u))).symm

/-- The first marginal of the limit is the quadratic reference path limit.
Conditionally on that path, the pin is the shifted circular Gaussian of
the continuum Schur source. The same path limit works for all microscopic
separations and all bounded bulk-center sequences. -/
theorem exists_tendsto_integral_trueFrame_crossoverRankTwoPinJointPath
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    let Qₙ n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath 2 (l n)
    let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ (Qₙ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ (s : ℕ → ℂ), (∀ᶠ n in atTop, ‖s n‖ ≤ 1) → ∀ (z : ℂ) (f : BoundedContinuousFunction (X × ℂ) ℂ),
        let E n (v : U[l n]) (u : ℂ) := -crossoverSourcePositiveShiftedExponent (W n) (s n) !![z,u;0,-z] v
        let G (y : X) (u : ℂ) := crossoverSourcePositiveContinuumCost !![z,u;0,-z] y
        Tendsto (fun n ↦ ∫ p, f (Y n p.1,p.2) ∂crossoverSchurPinJointLaw (μ n) (E n)) atTop
          (𝓝 (∫ p, f p ∂crossoverSchurPinJointLaw (Q:Measure X) G)) := by
  intro hFin Qₙ Y μ
  obtain ⟨Q,hQ,hTest⟩ := exists_tendsto_integral_ginibreFrameNormalizedTruePath 1 q hq₀ hδ hδ' hq hBulk
    hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,?_⟩
  intro s hs z f E G
  have hTrace (u : ℂ) : (!![z,u;0,-z] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    rw [Matrix.trace_fin_two]; change z + -z = 0; exact add_neg_cancel z
  have he n (x : U[l n]) := crossoverSchurPinHasSquare_bulk (by exact_mod_cast hW n : 0<(W n:ℝ)) (s n) z (-z) x
  have hg (y : X) := crossoverSchurPinHasSquare_continuum z (-z) y
  have hme n i : Measurable (fun x ↦ E n x (crossoverSchurPinProbe i)) :=
    (measurable_crossoverSourcePositiveShiftedExponent (W n:ℝ) (s n) _ (hTrace _)).neg
  have hmg i : Measurable (fun y ↦ G y (crossoverSchurPinProbe i)) :=
    (continuous_crossoverSourcePositiveContinuumCost _).measurable
  have hY n : Measurable (Y n) := measurable_crossoverClosedTangentStatePath 2 (l n)
  let F n (p : U[l n] × ℂ) := f (Y n p.1,p.2)
  have hF n : Measurable (F n) := f.continuous.measurable.comp (((hY n).comp measurable_fst).prodMk measurable_snd)
  let P n := crossoverSchurPinJointLaw (μ n) (E n)
  let R n := crossoverSchurPinJointLaw (μ n) (fun x ↦ G (Y n x))
  let K := crossoverSchurPinFellerTest z (-z) f
  have finμ (n : ℕ) : IsFiniteMeasure (μ n) := by
    let ν := ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n)
    constructor
    change (ν univ)⁻¹ * ν univ < ⊤
    by_cases h₀ : ν univ = 0
    · simp [h₀]
    by_cases h₁ : ν univ = ⊤
    · simp [h₁]
    rw [ENNReal.inv_mul_cancel h₀ h₁]
    exact ENNReal.one_lt_top
  have hR (n : ℕ) : (∫ p, F n p ∂R n) = ∫ v, K (Y n v) ∂μ n := by
    let _ := finμ n
    rw [show R n = _ from rfl,integral_crossoverSchurPinJointLaw (μ n) _ (fun x ↦ hg (Y n x))
      (fun i ↦ (hmg i).comp (hY n)) _ (hF n) (fun p ↦ f.norm_coe_le_norm _)]
    simp_rw [K,crossoverSchurPinFellerTest_apply]
    rfl
  have hJ : (∫ p, f p ∂crossoverSchurPinJointLaw (Q:Measure X) G) = ∫ y, K y ∂(Q:Measure X) := by
    rw [integral_crossoverSchurPinJointLaw _ _ hg hmg _ f.continuous.measurable f.norm_coe_le_norm]
    simp_rw [K,crossoverSchurPinFellerTest_apply]
  have hTV := tendsto_etvDist_trueFrame_crossoverRankTwoPinJointLaw q hq₀ hδ hδ' hq hBulk hQL l W
    hL hW hWide hτ hRatio s hs z
  have hTVr : Tendsto (fun n ↦ tvDist (P n) (R n)) atTop (𝓝 0) := by
    simpa only [tvDist,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hTV
  have hDiff : Tendsto (fun n ↦ ‖(∫ p, F n p ∂P n)-(∫ p, F n p ∂R n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa only [mul_zero] using hTVr.const_mul (2*‖f‖))
    intro n
    let _ := finμ n
    let _ : IsFiniteMeasure (P n) := ⟨(crossoverSchurPinJointLaw_univ _ _ (he n) (hme n)).trans_lt (measure_lt_top _ _)⟩
    let _ : IsFiniteMeasure (R n) := ⟨(crossoverSchurPinJointLaw_univ _ _ (fun v ↦ hg (Y n v))
      (fun i ↦ (hmg i).comp (hY n))).trans_lt (measure_lt_top _ _)⟩
    exact norm_integral_complex_sub_le_mul_tvDist_of_bound (P n) (R n) (hF n) (fun p ↦ f.norm_coe_le_norm _)
  rw [hJ]
  apply tendsto_of_tendsto_of_dist ((hTest K).congr (fun n ↦ (hR n).symm))
  change Tendsto (fun n ↦ dist (∫ p, F n p ∂R n) (∫ p, F n p ∂P n)) atTop (𝓝 0)
  simpa only [dist_eq_norm] using hDiff.congr (fun n ↦ norm_sub_rev _ _)

end NHBandPoisson
