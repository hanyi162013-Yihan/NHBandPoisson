module

public import NHBandPoisson.CrossoverShearTerminalProjection
public import NHBandPoisson.WeakMeasureUniformMoment

/-! Weak convergence of drivers with uniformly controlled fourth
moments gives convergence of the cross moment with the endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_integral_id_of_crossover_weak_square_bound
    {P : ℕ→ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hWeak : Tendsto P atTop (𝓝 Q)) (hQI : Integrable id (Q:Measure ℝ))
    (hPI : ∀ᶠ n in atTop,Integrable id (P n:Measure ℝ)) {B : ℝ}
    (hSq : ∀ᶠ n in atTop,Integrable (fun u : ℝ ↦ u^2) (P n:Measure ℝ) ∧
      (∫ u : ℝ,u^2 ∂(P n:Measure ℝ))≤B) :
    Tendsto (fun n ↦ ∫ u : ℝ,u ∂(P n:Measure ℝ)) atTop (𝓝 (∫ u : ℝ,u ∂(Q:Measure ℝ))) := by
  let G (a x : ℝ) := max 0 (a*x)
  have hG (a : ℝ) : Continuous (G a) := continuous_const.max (continuous_const.mul continuous_id)
  have hDom (a x : ℝ) (ha : |a|=1) : G a x≤|x| := by
    unfold G
    apply max_le (abs_nonneg _)
    calc
      _ ≤ |a*x| := le_abs_self _
      _ = |x| := by rw [abs_mul,ha,one_mul]
  have hI (a : ℝ) (ha : |a|=1) {μ : Measure ℝ} (hμ : Integrable id μ) : Integrable (G a) μ := by
    refine hμ.mono (hG a).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖G a x‖≤‖x‖
    rw [Real.norm_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
    exact hDom a x ha
  have hL (a : ℝ) (ha : |a|=1) :
      Tendsto (fun n ↦ ∫ u,G a u ∂(P n:Measure ℝ)) atTop (𝓝 (∫ u,G a u ∂(Q:Measure ℝ))) := by
    apply tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound hWeak
      (hG a) (fun _ ↦ le_max_left _ _) (hI a ha hQI) (hPI.mono fun _ h ↦ hI a ha h)
    filter_upwards [hSq] with n hn
    have hb (x : ℝ) : (G a x)^2≤x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (le_max_left _ _) (hDom a x ha) 2
    have hi : Integrable (fun x ↦ (G a x)^2) (P n:Measure ℝ) := by
      refine hn.1.mono' ((hG a).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb x
    exact ⟨hi,(integral_mono hi hn.1 hb).trans hn.2⟩
  have hEq {μ : Measure ℝ} (hμ : Integrable id μ) :
      (∫ x,G 1 x ∂μ)-(∫ x,G (-1) x ∂μ)=∫ x : ℝ,x ∂μ := by
    rw [← integral_sub (hI 1 (by norm_num) hμ) (hI (-1) (by norm_num) hμ)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change max 0 (1*x)-max 0 ((-1)*x)=x
    rw [one_mul,neg_one_mul]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have h := (hL 1 (by norm_num)).sub (hL (-1) (by norm_num))
  rw [hEq hQI] at h
  exact h.congr' (hPI.mono fun _ hn ↦ hEq hn)


local notation "X" => C(unitInterval,ℝ)

private theorem abs_crossover_pathEndpointProduct_le (f : X) (t : unitInterval) :
    |f t*f 1|≤‖f‖^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul (by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm t)
    (by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm 1) (abs_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 5800000 in
theorem tendsto_crossover_pathEndpoint_crossMoment_of_fourth_bound
    {P : ℕ→ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hWeak : Tendsto P atTop (𝓝 Q))
    {t : ℕ→unitInterval} {t₀ : unitInterval} (hTime : Tendsto t atTop (𝓝 t₀))
    (hQ : Integrable (fun f : X ↦ ‖f‖^2) (Q:Measure X))
    (hP : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^2) (P n:Measure X))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^4) (P n:Measure X) ∧
      (∫ f : X,‖f‖^4 ∂(P n:Measure X))≤B) :
    Tendsto (fun n ↦ ∫ f : X,f (t n)*f 1 ∂(P n:Measure X)) atTop
      (𝓝 (∫ f : X,f t₀*f 1 ∂(Q:Measure X))) := by
  let F (s : unitInterval) (f : X) := f s*f 1
  have hF : Continuous (fun p : unitInterval×X ↦ F p.1 p.2) := by
    change Continuous (fun p : unitInterval×X ↦ p.2 p.1*p.2 1)
    exact (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_eval_const (1:unitInterval)).comp continuous_snd)
  have hFs (s : unitInterval) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  let S (n : ℕ) := (P n).map (F (t n))
  let U := Q.map (F t₀)
  have hS : Tendsto S atTop (𝓝 U) :=
    (continuous_probabilityMeasure_map_of_joint_continuous hF).continuousAt.tendsto.comp
      (hTime.prodMk_nhds hWeak)
  have hRead {μ : ProbabilityMeasure X} {s : unitInterval}
      (h₂ : Integrable (fun f : X ↦ ‖f‖^2) (μ:Measure X)) :
      Integrable id (μ.map (F s):Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (integrable_map_measure continuous_id.aestronglyMeasurable (hFs s).measurable.aemeasurable).mpr
    exact h₂.mono' (hFs s).aestronglyMeasurable
      (ae_of_all _ fun f ↦ abs_crossover_pathEndpointProduct_le f s)
  have hMom : ∀ᶠ n in atTop,Integrable (fun u : ℝ ↦ u^2) (S n:Measure ℝ) ∧
      (∫ u : ℝ,u^2 ∂(S n:Measure ℝ))≤B := by
    filter_upwards [hFour] with n hn
    have hDom (f : X) : (F (t n) f)^2≤‖f‖^4 := by
      have hSq := pow_le_pow_left₀ (abs_nonneg _) (abs_crossover_pathEndpointProduct_le f (t n)) 2
      simpa only [sq_abs,← pow_mul,show (2:ℕ)*2=4 by decide] using hSq
    have hI : Integrable (fun f : X ↦ (F (t n) f)^2) (P n:Measure X) :=
      hn.1.mono' ((hFs (t n)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom f)
    change Integrable _ (((P n).map (F (t n))):Measure ℝ) ∧
      (∫ u : ℝ,u^2 ∂((P n).map (F (t n)):Measure ℝ))≤B
    rw [ProbabilityMeasure.toMeasure_map]
    refine ⟨(integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      (hFs (t n)).measurable.aemeasurable).mpr hI,?_⟩
    have hSq : Continuous (fun u : ℝ ↦ u^2) := continuous_id.pow 2
    rw [integral_map (hFs (t n)).measurable.aemeasurable hSq.aestronglyMeasurable]
    exact (integral_mono hI hn.1 hDom).trans hn.2
  have h := tendsto_integral_id_of_crossover_weak_square_bound hS (hRead hQ)
    (hP.mono fun _ hn ↦ hRead hn) hMom
  have hEq (μ : ProbabilityMeasure X) (s : unitInterval) :
      (∫ x : ℝ,x ∂(μ.map (F s):Measure ℝ))=∫ f : X,F s f ∂(μ:Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (hFs s).measurable.aemeasurable continuous_id.aestronglyMeasurable
  simpa only [S,U,hEq,F] using h


def crossoverPathEndpointCrossMoment (μ : ProbabilityMeasure X) : X :=
  ∫ f : X,(f 1) • f ∂(μ:Measure X)

theorem crossoverPathEndpointCrossMoment_apply (μ : ProbabilityMeasure X)
    (h₂ : Integrable (fun f : X ↦ ‖f‖^2) (μ:Measure X)) (s : unitInterval) :
    crossoverPathEndpointCrossMoment μ s=∫ f : X,f s*f 1 ∂(μ:Measure X) := by
  have hEval : Continuous (fun f : X ↦ f 1) := continuous_eval_const (1:unitInterval)
  have hCont : Continuous (fun f : X ↦ (f 1) • f) :=
    continuous_smul.comp (hEval.prodMk continuous_id)
  have hI : Integrable (fun f : X ↦ (f 1) • f) (μ:Measure X) := by
    refine h₂.mono' hCont.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    rw [norm_smul,pow_two]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm 1) (norm_nonneg _)
  let E : X→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ s
  calc
    _ = E (∫ f : X,(f 1) • f ∂(μ:Measure X)) := rfl
    _ = ∫ f : X,E ((f 1) • f) ∂(μ:Measure X) := (E.integral_comp_comm hI).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun f ↦ by
      change f 1*f s=f s*f 1
      exact mul_comm _ _)

set_option maxHeartbeats 6500000 in
theorem tendsto_crossoverPathEndpointCrossMoment_of_fourth_bound
    {P : ℕ→ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hWeak : Tendsto P atTop (𝓝 Q))
    (hQ : Integrable (fun f : X ↦ ‖f‖^2) (Q:Measure X))
    (hP : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^2) (P n:Measure X))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^4) (P n:Measure X) ∧
      (∫ f : X,‖f‖^4 ∂(P n:Measure X))≤B) :
    Tendsto (fun n ↦ crossoverPathEndpointCrossMoment (P n)) atTop
      (𝓝 (crossoverPathEndpointCrossMoment Q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hBad : ∃ᶠ n in atTop,ε≤dist (crossoverPathEndpointCrossMoment (P n))
      (crossoverPathEndpointCrossMoment Q) := by
    simpa only [not_lt] using (not_eventually.mp h)
  obtain ⟨φ,hφ,hφBad⟩ := extraction_of_frequently_atTop hBad
  let D (n : ℕ) := crossoverPathEndpointCrossMoment (P (φ n))-crossoverPathEndpointCrossMoment Q
  have hBadPoint (n : ℕ) : ∃ t : unitInterval,ε/2<‖D n t‖ := by
    by_contra! hAll
    have hNorm := (ContinuousMap.norm_le (f:=D n) (half_pos hε).le).mpr hAll
    exact (not_lt_of_ge (hφBad n)) (by
      rw [dist_eq_norm]
      exact hNorm.trans_lt (half_lt_self hε))
  choose t ht using hBadPoint
  obtain ⟨s,ψ,hψ,hTime⟩ := CompactSpace.tendsto_subseq t
  let κ := φ ∘ ψ
  have hκ : Tendsto κ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hMom := tendsto_crossover_pathEndpoint_crossMoment_of_fourth_bound (hWeak.comp hκ) hTime
    hQ (hκ.eventually hP) (hκ.eventually hFour)
  have hPath : Tendsto (fun n ↦ crossoverPathEndpointCrossMoment (P (κ n)) (t (ψ n))) atTop
      (𝓝 (crossoverPathEndpointCrossMoment Q s)) := by
    rw [crossoverPathEndpointCrossMoment_apply Q hQ]
    apply hMom.congr'
    filter_upwards [hκ.eventually hP] with n hn
    exact (crossoverPathEndpointCrossMoment_apply (P (κ n)) hn (t (ψ n))).symm
  have hRef : Tendsto (fun n ↦ crossoverPathEndpointCrossMoment Q (t (ψ n))) atTop
      (𝓝 (crossoverPathEndpointCrossMoment Q s)) :=
    (crossoverPathEndpointCrossMoment Q).continuous.continuousAt.tendsto.comp hTime
  have hNorm : Tendsto (fun n ↦ ‖D (ψ n) (t (ψ n))‖) atTop (𝓝 0) := by
    simpa only [D,κ,Function.comp_apply,ContinuousMap.sub_apply,sub_self,norm_zero] using
      (hPath.sub hRef).norm
  obtain ⟨n,hn⟩ := (hNorm.eventually (Iio_mem_nhds (half_pos hε))).exists
  exact (not_lt_of_ge hn.le) (ht (ψ n))


def crossoverScalarTerminalCoefficient (K : X) :
    C(unitInterval,ℝ→L[ℝ]ℝ) :=
  ⟨fun s ↦ ((K 1)⁻¹*K s) • ContinuousLinearMap.id ℝ ℝ,
    (K.continuous.const_mul (K 1)⁻¹).smul continuous_const⟩

theorem continuousAt_crossoverScalarTerminalCoefficient (K : X) (hK : K 1≠0) :
    ContinuousAt crossoverScalarTerminalCoefficient K := by
  let T : X→C(unitInterval,ℝ→L[ℝ]ℝ) := fun f ↦ ⟨fun s ↦ f s • ContinuousLinearMap.id ℝ ℝ,
    f.continuous.smul continuous_const⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : X×unitInterval ↦ p.1 p.2 • ContinuousLinearMap.id ℝ ℝ)
    have hEval : Continuous (fun p : X×unitInterval ↦ p.1 p.2) := continuous_eval
    exact continuous_smul.comp (hEval.prodMk continuous_const)
  have hInv : ContinuousAt (fun f : X ↦ (f 1)⁻¹) K :=
    (continuous_eval_const (1:unitInterval)).continuousAt.inv₀ hK
  have h := hT.continuousAt.comp (x:=K) (hInv.smul continuousAt_id)
  refine h.congr (Eventually.of_forall ?_)
  intro f
  ext s
  rfl

set_option maxHeartbeats 5400000 in
theorem tendsto_crossoverScalarTerminalProjectedLaw_of_fourth_bound
    {P : ℕ→ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hWeak : Tendsto P atTop (𝓝 Q))
    (hQ : Integrable (fun f : X ↦ ‖f‖^2) (Q:Measure X))
    (hP : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^2) (P n:Measure X))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun f : X ↦ ‖f‖^4) (P n:Measure X) ∧
      (∫ f : X,‖f‖^4 ∂(P n:Measure X))≤B)
    (hEnd : crossoverPathEndpointCrossMoment Q 1≠0) :
    let A n := crossoverScalarTerminalCoefficient (crossoverPathEndpointCrossMoment (P n))
    let A₀ := crossoverScalarTerminalCoefficient (crossoverPathEndpointCrossMoment Q)
    Tendsto (fun n ↦ (P n).map (crossoverTerminalRegressionPath (A n))) atTop
      (𝓝 (Q.map (crossoverTerminalRegressionPath A₀))) := by
  intro A A₀
  have hK := tendsto_crossoverPathEndpointCrossMoment_of_fourth_bound hWeak hQ hP hFour
  have hC := (continuousAt_crossoverScalarTerminalCoefficient _ hEnd).tendsto.comp hK
  exact tendsto_crossoverTerminalRegressionPathLaw A P hC hWeak

set_option maxHeartbeats 8500000 in
theorem tendsto_crossover_integral_path_of_fourth_bound
    {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (F : Y→X) (hF : Continuous F) (hBound : ∀ y,‖F y‖≤‖y‖^2)
    {P : ℕ→ProbabilityMeasure Y} {Q : ProbabilityMeasure Y}
    (hWeak : Tendsto P atTop (𝓝 Q))
    (hQ : Integrable (fun y : Y ↦ ‖y‖^2) (Q:Measure Y))
    (hP : ∀ᶠ n in atTop,Integrable (fun y : Y ↦ ‖y‖^2) (P n:Measure Y))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun y : Y ↦ ‖y‖^4) (P n:Measure Y) ∧
      (∫ y : Y,‖y‖^4 ∂(P n:Measure Y))≤B) :
    Tendsto (fun n ↦ ∫ y,F y ∂(P n:Measure Y)) atTop (𝓝 (∫ y,F y ∂(Q:Measure Y))) := by
  let J (s : unitInterval) (y : Y) := F y s
  have hJ : Continuous (fun p : unitInterval×Y ↦ J p.1 p.2) :=
    continuous_eval.comp ((hF.comp continuous_snd).prodMk continuous_fst)
  have hJs (s : unitInterval) : Continuous (J s) :=
    hJ.comp (continuous_const.prodMk continuous_id)
  have hPoint (s : unitInterval) (y : Y) : |J s y|≤‖y‖^2 := by
    rw [← Real.norm_eq_abs]
    exact ((F y).norm_coe_le_norm s).trans (hBound y)
  have hRead {μ : ProbabilityMeasure Y} (s : unitInterval)
      (h₂ : Integrable (fun y : Y ↦ ‖y‖^2) (μ:Measure Y)) :
      Integrable id (μ.map (J s):Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (integrable_map_measure continuous_id.aestronglyMeasurable (hJs s).measurable.aemeasurable).mpr
    exact h₂.mono' (hJs s).aestronglyMeasurable (ae_of_all _ (hPoint s))
  have hFourth {μ : ProbabilityMeasure Y} (s : unitInterval)
      (h₄ : Integrable (fun y : Y ↦ ‖y‖^4) (μ:Measure Y))
      (hB : (∫ y : Y,‖y‖^4 ∂(μ:Measure Y))≤B) :
      Integrable (fun u : ℝ ↦ u^2) (μ.map (J s):Measure ℝ) ∧
      (∫ u : ℝ,u^2 ∂(μ.map (J s):Measure ℝ))≤B := by
    have hDom (y : Y) : (J s y)^2≤‖y‖^4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hPoint s y) 2
      simpa only [sq_abs,← pow_mul,show (2:ℕ)*2=4 by decide] using h
    have hI : Integrable (fun y : Y ↦ (J s y)^2) (μ:Measure Y) :=
      h₄.mono' ((hJs s).pow 2).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom y)
    rw [ProbabilityMeasure.toMeasure_map]
    have hSq : Continuous (fun u : ℝ ↦ u^2) := continuous_id.pow 2
    refine ⟨(integrable_map_measure hSq.aestronglyMeasurable (hJs s).measurable.aemeasurable).mpr hI,?_⟩
    rw [integral_map (hJs s).measurable.aemeasurable hSq.aestronglyMeasurable]
    exact (integral_mono hI h₄ hDom).trans hB
  have hEq (μ : ProbabilityMeasure Y) (s : unitInterval) :
      (∫ x : ℝ,x ∂(μ.map (J s):Measure ℝ))=∫ y : Y,J s y ∂(μ:Measure Y) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (hJs s).measurable.aemeasurable continuous_id.aestronglyMeasurable
  let A (μ : ProbabilityMeasure Y) : X := ∫ y,F y ∂(μ:Measure Y)
  have hEval {μ : ProbabilityMeasure Y} (s : unitInterval)
      (h₂ : Integrable (fun y : Y ↦ ‖y‖^2) (μ:Measure Y)) :
      A μ s=∫ y : Y,J s y ∂(μ:Measure Y) := by
    have hi : Integrable F (μ:Measure Y) :=
      h₂.mono' hF.aestronglyMeasurable (ae_of_all _ hBound)
    exact ((ContinuousMap.evalCLM ℝ s : X→L[ℝ]ℝ).integral_comp_comm hi).symm
  change Tendsto (fun n ↦ A (P n)) atTop (𝓝 (A Q))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hBad : ∃ᶠ n in atTop,ε≤dist (A (P n)) (A Q) := by
    simpa only [not_lt] using not_eventually.mp h
  obtain ⟨φ,hφ,hφBad⟩ := extraction_of_frequently_atTop hBad
  let D (n : ℕ) := A (P (φ n))-A Q
  have hBadPoint (n : ℕ) : ∃ t : unitInterval,ε/2<‖D n t‖ := by
    by_contra! hAll
    have hNorm := (ContinuousMap.norm_le (f:=D n) (half_pos hε).le).mpr hAll
    exact (not_lt_of_ge (hφBad n)) (by
      rw [dist_eq_norm]
      exact hNorm.trans_lt (half_lt_self hε))
  choose t ht using hBadPoint
  obtain ⟨s,ψ,hψ,hTime⟩ := CompactSpace.tendsto_subseq t
  let κ := φ∘ψ
  have hκ : Tendsto κ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let S (n : ℕ) := (P (κ n)).map (J (t (ψ n)))
  let U := Q.map (J s)
  have hS : Tendsto S atTop (𝓝 U) :=
    (continuous_probabilityMeasure_map_of_joint_continuous hJ).continuousAt.tendsto.comp
      (hTime.prodMk_nhds (hWeak.comp hκ))
  have hMom := tendsto_integral_id_of_crossover_weak_square_bound hS (hRead s hQ)
    ((hκ.eventually hP).mono fun n hn ↦ hRead (t (ψ n)) hn)
    ((hκ.eventually hFour).mono fun n hn ↦ hFourth (t (ψ n)) hn.1 hn.2)
  have hPath : Tendsto (fun n ↦ A (P (κ n)) (t (ψ n))) atTop (𝓝 (A Q s)) := by
    rw [hEval s hQ,← hEq]
    apply hMom.congr'
    filter_upwards [hκ.eventually hP] with n hn
    exact (hEq (P (κ n)) (t (ψ n))).trans (hEval (t (ψ n)) hn).symm
  have hRef : Tendsto (fun n ↦ A Q (t (ψ n))) atTop (𝓝 (A Q s)) :=
    (A Q).continuous.continuousAt.tendsto.comp hTime
  have hNorm : Tendsto (fun n ↦ ‖D (ψ n) (t (ψ n))‖) atTop (𝓝 0) := by
    simpa only [D,κ,Function.comp_apply,ContinuousMap.sub_apply,sub_self,norm_zero] using
      (hPath.sub hRef).norm
  obtain ⟨n,hn⟩ := (hNorm.eventually (Iio_mem_nhds (half_pos hε))).exists
  exact (not_lt_of_ge hn.le) (ht (ψ n))

end NHBandPoisson
