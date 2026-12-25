module

public import NHBandPoisson.CrossoverSchurPinAnnealedTV

/-! The upper-pin kernels define joint frame and pin measures. Their
total variation is exactly the frame integral of the conditional total
variation, with the normalization performed separately in each fiber. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

def crossoverSchurPinDensity (E : ℂ → ℝ) (u : ℂ) : ℝ :=
  Real.exp (-E u) / ∫ t, Real.exp (-E t)

private theorem pinDensity_unit {E : ℂ → ℝ} (h : CrossoverSchurPinHasSquare E) :
    (∀ u, 0 < crossoverSchurPinDensity E u) ∧ Integrable (crossoverSchurPinDensity E) ∧
    (∫⁻ u, ENNReal.ofReal (crossoverSchurPinDensity E u)) = 1 := by
  obtain ⟨hm,hi⟩ := crossoverSchurPinHasSquare.regular h
  have hZ := integral_pos_of_measurable_pos volume hm hi (fun _ ↦ Real.exp_pos _)
  have hpos (u : ℂ) : 0 < crossoverSchurPinDensity E u := div_pos (Real.exp_pos _) hZ
  have hI : Integrable (crossoverSchurPinDensity E) := hi.div_const _
  refine ⟨hpos,hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun u ↦ (hpos u).le)]
  simp only [crossoverSchurPinDensity,integral_div,div_self hZ.ne',ENNReal.ofReal_one]

theorem measurable_crossoverSchurPinDensity_uncurry {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → ℂ → ℝ) (h : ∀ x, CrossoverSchurPinHasSquare (E x))
    (hm : ∀ i, Measurable (fun x ↦ E x (crossoverSchurPinProbe i))) :
    Measurable (fun q : Ω × ℂ ↦ crossoverSchurPinDensity (E q.1) q.2) := by
  let a (x : Ω) := crossoverSchurPinCoefficients (E x ∘ crossoverSchurPinProbe)
  have ha : Measurable a := continuous_crossoverSchurPinCoefficients.measurable.comp (measurable_pi_iff.mpr hm)
  have hmE : Measurable (fun q : Ω × ℂ ↦ E q.1 q.2) := by
    have heq (q : Ω × ℂ) : E q.1 q.2 = crossoverSchurPinForm (a q.1) q.2 := by
      obtain ⟨p,_,c,d,hf⟩ := h q.1
      exact (crossoverSchurPinForm_of_square _ c p d hf q.2).1.symm
    simp_rw [funext heq]
    have hi (i : Fin 4) : Measurable (fun q : Ω × ℂ ↦ a q.1 i) :=
      ((measurable_pi_apply i).comp ha).comp measurable_fst
    exact (((hi 0).add ((hi 1).mul (Complex.measurable_re.comp measurable_snd))).add
      ((hi 2).mul (Complex.measurable_im.comp measurable_snd))).add
        ((hi 3).mul (Complex.continuous_normSq.measurable.comp measurable_snd))
  have hZ : Measurable (fun x ↦ ∫ u, Real.exp (-E x u)) :=
    hmE.neg.exp.stronglyMeasurable.integral_prod_right'.measurable
  exact hmE.neg.exp.div (hZ.comp measurable_fst)

def crossoverSchurPinJointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℂ → ℝ) :
    Measure (Ω × ℂ) :=
  (μ.prod volume).withDensity (fun q ↦ ENNReal.ofReal (crossoverSchurPinDensity (E q.1) q.2))

theorem crossoverSchurPinJointLaw_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℂ → ℝ)
    (h : ∀ x, CrossoverSchurPinHasSquare (E x)) (hm : ∀ i, Measurable (fun x ↦ E x (crossoverSchurPinProbe i))) :
    crossoverSchurPinJointLaw μ E univ = μ univ := by
  rw [crossoverSchurPinJointLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_prod _ (measurable_crossoverSchurPinDensity_uncurry E h hm).ennreal_ofReal.aemeasurable]
  simp_rw [fun x ↦ (pinDensity_unit (h x)).2.2,lintegral_const,one_mul]

private theorem etvDist_pos_densities {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 < f x) (hg₀ : ∀ x, 0 < g x)
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hQ : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    etvDist P Q = ∫⁻ x, ENNReal.ofReal |f x-g x| ∂μ := by
  let d (x : Ω) := ENNReal.ofReal (f x / g x)
  have hd : Measurable d := (hf.div hg).ennreal_ofReal
  have hD : Q.withDensity d = P := by
    rw [hQ,← withDensity_mul μ hg.ennreal_ofReal hd,hP]
    congr 1
    ext x
    change ENNReal.ofReal (g x) * ENNReal.ofReal (f x/g x) = ENNReal.ofReal (f x)
    rw [← ENNReal.ofReal_mul (hg₀ x).le]
    congr 1
    field_simp [(hg₀ x).ne']
  have hI : Integrable d Q := by
    refine ⟨hd.aestronglyMeasurable,?_⟩
    change (∫⁻ x, d x ∂Q) < ⊤
    have heq := withDensity_apply (μ := Q) d MeasurableSet.univ
    rw [Measure.restrict_univ,hD] at heq
    exact heq ▸ measure_lt_top _ _
  rw [← hD,etvDist_withDensity_self_eq_lintegral hI,hQ,
    lintegral_withDensity_eq_lintegral_mul μ (g := fun x ↦ ‖(1:ℝ)-(d x).toReal‖ₑ) hg.ennreal_ofReal ((measurable_const.sub hd.ennreal_toReal).enorm)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (g x) * ‖(1:ℝ)-(d x).toReal‖ₑ = _
  rw [Real.enorm_eq_ofReal_abs]
  dsimp only [d]
  rw [ENNReal.toReal_ofReal (div_pos (hf₀ x) (hg₀ x)).le,← ENNReal.ofReal_mul (hg₀ x).le]
  have heq : g x*(1-f x/g x) = g x - f x := by field_simp [(hg₀ x).ne']
  congr 1
  calc
    _ = |g x*(1-f x/g x)| := by rw [abs_mul,abs_of_pos (hg₀ x)]
    _ = |f x-g x| := by rw [heq,abs_sub_comm]

/-- Exact disintegration identity in total variation for two nondegenerate
pin kernels with a common finite frame measure. -/
theorem etvDist_crossoverSchurPinJointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E G : Ω → ℂ → ℝ) (hE : ∀ x, CrossoverSchurPinHasSquare (E x)) (hG : ∀ x, CrossoverSchurPinHasSquare (G x))
    (hmE : ∀ i, Measurable (fun x ↦ E x (crossoverSchurPinProbe i)))
    (hmG : ∀ i, Measurable (fun x ↦ G x (crossoverSchurPinProbe i))) :
    etvDist (crossoverSchurPinJointLaw μ E) (crossoverSchurPinJointLaw μ G) =
      ∫⁻ x, ENNReal.ofReal (tvDist (crossoverSchurPinLaw (E x)) (crossoverSchurPinLaw (G x))) ∂μ := by
  have fin (H : Ω → ℂ → ℝ) (h : ∀ x, CrossoverSchurPinHasSquare (H x))
      (hm : ∀ i, Measurable (fun x ↦ H x (crossoverSchurPinProbe i))) : IsFiniteMeasure (crossoverSchurPinJointLaw μ H) :=
    ⟨(crossoverSchurPinJointLaw_univ μ H h hm).trans_lt (measure_lt_top _ _)⟩
  let : IsFiniteMeasure (crossoverSchurPinJointLaw μ E) := fin E hE hmE
  let : IsFiniteMeasure (crossoverSchurPinJointLaw μ G) := fin G hG hmG
  let e (q : Ω × ℂ) := crossoverSchurPinDensity (E q.1) q.2
  let g (q : Ω × ℂ) := crossoverSchurPinDensity (G q.1) q.2
  have he := measurable_crossoverSchurPinDensity_uncurry E hE hmE
  have hg := measurable_crossoverSchurPinDensity_uncurry G hG hmG
  rw [etvDist_pos_densities (μ.prod volume) e g he hg (fun q ↦ (pinDensity_unit (hE q.1)).1 _)
    (fun q ↦ (pinDensity_unit (hG q.1)).1 _) (crossoverSchurPinJointLaw μ E) (crossoverSchurPinJointLaw μ G) rfl rfl,lintegral_prod (fun x ↦ ENNReal.ofReal |e x-g x|) ((continuous_abs.measurable.comp (he.sub hg)).ennreal_ofReal.aemeasurable)]
  apply lintegral_congr
  intro x
  have hfin (H : ℂ → ℝ) (h : CrossoverSchurPinHasSquare H) : IsFiniteMeasure (crossoverSchurPinLaw H) := by
    constructor
    rw [crossoverSchurPinLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (pinDensity_unit h).2.2.trans_lt ENNReal.one_lt_top
  let : IsFiniteMeasure (crossoverSchurPinLaw (E x)) := hfin _ (hE x)
  let : IsFiniteMeasure (crossoverSchurPinLaw (G x)) := hfin _ (hG x)
  rw [ofReal_tvDist]
  exact (etvDist_pos_densities volume _ _ (he.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id)) ((pinDensity_unit (hE x)).1)
    ((pinDensity_unit (hG x)).1) (crossoverSchurPinLaw (E x)) (crossoverSchurPinLaw (G x)) rfl rfl).symm

/-- For centered pairs of microscopic marks, the joint finite frame and
normalized upper-pin law approaches the law obtained by drawing the
continuum pin on the same frame path, in total variation. -/
theorem tendsto_etvDist_trueFrame_crossoverRankTwoPinJointLaw
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (s : ℕ → ℂ) (hs : ∀ᶠ n in atTop, ‖s n‖ ≤ 1) (z : ℂ) :
    let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
    let E n (v : GinibreHermitianComponent 2 → RingIncrements (l n+1)) (u : ℂ) :=
      -crossoverSourcePositiveShiftedExponent (W n) (s n) !![z,u;0,-z] v
    let G n (v : GinibreHermitianComponent 2 → RingIncrements (l n+1)) (u : ℂ) :=
      crossoverSourcePositiveContinuumCost !![z,u;0,-z] (crossoverClosedTangentStatePath 2 (l n) v)
    Tendsto (fun n ↦ etvDist (crossoverSchurPinJointLaw (μ n) (E n))
      (crossoverSchurPinJointLaw (μ n) (G n))) atTop (𝓝 0) := by
  intro μ E G
  apply (tendsto_lintegral_trueFrame_crossoverRankTwoConditionalPinTV q hq₀ hδ hδ' hq hBulk hQL l W
    hL hW hWide hτ hRatio s hs z).congr
  intro n
  let ν := ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n)
  let : IsFiniteMeasure (μ n) := by
    constructor
    change (ν univ)⁻¹ * ν univ < ⊤
    by_cases h₀ : ν univ = 0
    · simp [h₀]
    by_cases h₁ : ν univ = ⊤
    · simp [h₁]
    rw [ENNReal.inv_mul_cancel h₀ h₁]
    exact ENNReal.one_lt_top
  have hT (u : ℂ) : (!![z,u;0,-z] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    rw [Matrix.trace_fin_two]; change z + -z = 0; exact add_neg_cancel z
  exact (etvDist_crossoverSchurPinJointLaw (μ n) (E n) (G n)
    (fun v ↦ crossoverSchurPinHasSquare_bulk (by exact_mod_cast hW n) (s n) z (-z) v)
    (fun v ↦ crossoverSchurPinHasSquare_continuum z (-z) _)
    (fun i ↦ (measurable_crossoverSourcePositiveShiftedExponent (W n:ℝ) (s n) _ (hT (crossoverSchurPinProbe i))).neg)
    (fun i ↦ (continuous_crossoverSourcePositiveContinuumCost !![z,crossoverSchurPinProbe i;0,-z]).measurable.comp
      (measurable_crossoverClosedTangentStatePath 2 (l n)))).symm

end NHBandPoisson
