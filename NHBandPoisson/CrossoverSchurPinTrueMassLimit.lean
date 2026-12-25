module

public import NHBandPoisson.CrossoverSchurPinPhysicalTail
public import NHBandPoisson.CircularGaussianAffineLaplace

/-! Full-plane convergence in L¹ of the annealed unnormalized rank-two
positive Schur densities at zero source shift. The frame weight can
have any limiting bulk parameter strictly below one. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set Metric
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X" => (C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ))

theorem exists_complex_gaussian_pin_tail {c p : ℝ} (hc : 0<c) (hp : 0<p) :
    ∃ R : ℕ, (∫⁻ v : ℂ in (closedBall 0 (R:ℝ))ᶜ,
      ENNReal.ofReal (Real.exp (-(c*‖v‖^2)))) ≤ ENNReal.ofReal p := by
  let f (v : ℂ) := Real.exp (-(c*‖v‖^2))
  let D (j : ℕ) := (closedBall (0:ℂ) (j:ℝ))ᶜ
  have hm : Measurable f := by fun_prop
  have hI : Integrable f := by
    by_contra h
    exact (div_pos Real.pi_pos hc).ne ((integral_undef h).symm.trans (integral_complex_exp_neg_mul_norm_sq hc))
  let μ := volume.withDensity (fun v ↦ ENNReal.ofReal (f v))
  have hD j : MeasurableSet (D j) := measurableSet_closedBall.compl
  let _ : IsFiniteMeasure μ := ⟨by
    change volume.withDensity _ univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_lt_top⟩
  have hT := tendsto_measure_iInter_atTop (μ:=μ) (s:=D) (fun j ↦ (hD j).nullMeasurableSet)
    (fun i j hij ↦ compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hij)))
    ⟨0,measure_ne_top μ _⟩
  have hAll : (⋂ j, D j)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨j,hj⟩ := exists_nat_ge ‖v‖
    exact mem_iInter.mp hv j (by change dist v 0 ≤ (j:ℝ); rwa [dist_zero_right])
  rw [hAll,measure_empty] at hT
  obtain ⟨j,hj⟩ := (hT.eventually_le_const (ENNReal.ofReal_pos.mpr hp)).exists
  refine ⟨j,?_⟩
  change μ (D j) ≤ _ at hj
  rwa [show μ = volume.withDensity _ from rfl,withDensity_apply _ (hD j)] at hj

theorem exists_eventually_crossoverSchurPinTrueDensity_tail_le
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) {p : ℝ} (hp : 0 < p) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ z w : ℂ, (∫⁻ v in (closedBall (0:ℂ) (R:ℝ))ᶜ,
      crossoverSchurPinTrueDensity (l n) (W n) (q n) z w v) ≤ ENNReal.ofReal p := by
  let r := p/(4*Real.pi)
  have hr : 0<r := div_pos hp (by positivity)
  obtain ⟨B,hB,hTail⟩ := exists_trueFrame_physicalPrefix_height_tube 1 q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio hr
  obtain ⟨R,hG⟩ := exists_complex_gaussian_pin_tail (inv_pos.mpr (sq_pos_of_pos hB)) (half_pos hp)
  have hE := tendsto_lintegral_crossoverPositiveFrameAction_excess 1 q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio
  refine ⟨R,?_⟩
  filter_upwards [hL.eventually_ge_atTop 2,hTail,hE.eventually_le_const (ENNReal.ofReal_pos.mpr hr)] with n hN hm ha
  intro z w
  have h := setLIntegral_crossoverSchurPinTrueDensity_le (W n) (hq n) hδ hδ' (hBulk n) (hW n)
    (by omega : 3 ≤ l n+1) z w (closedBall (0:ℂ) (R:ℝ))ᶜ hB
  refine h.trans ((add_le_add hG (mul_le_mul' le_rfl (add_le_add hm ha))).trans_eq ?_)
  rw [← ENNReal.ofReal_add hr.le hr.le,← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.ofReal_add (half_pos hp).le (mul_nonneg Real.pi_pos.le (add_nonneg hr.le hr.le))]
  congr 1
  dsimp [r]
  field_simp
  ring

def crossoverSchurPinLimitDensity (Q : ProbabilityMeasure X) (z w v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost !![z,v;0,w] x)) ∂(Q:Measure X)

theorem measurable_crossoverSchurPinLimitWeight (z w : ℂ) :
    Measurable (fun p : ℂ × X ↦ ENNReal.ofReal (Real.exp
      (-crossoverSourcePositiveContinuumCost !![z,p.1;0,w] p.2))) := by
  let H (p : ℂ × X) := ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost !![z,p.1;0,w] p.2))
  have hH : Measurable H := Measurable.comp
    (g:=fun p : M × X ↦ ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost p.1 p.2)))
    (f:=fun p : ℂ × X ↦ ((!![z,p.1;0,w]:M),p.2))
    (continuous_crossoverSourcePositiveContinuumCost_uncurry 2).neg.rexp.measurable.ennreal_ofReal
    (((continuous_crossoverSchurPinUpperMarks z w).measurable.comp measurable_fst).prodMk measurable_snd)
  exact hH

theorem measurable_crossoverSchurPinLimitDensity (Q : ProbabilityMeasure X) (z w : ℂ) :
    Measurable (crossoverSchurPinLimitDensity Q z w) := by
  have hH := measurable_crossoverSchurPinLimitWeight z w
  exact hH.lintegral_prod_right' (ν:=(Q:Measure X))

theorem tendsto_lintegral_abs_sub_of_closedBall_tight_bounded (f : ℕ → ℂ → ℝ≥0∞) (g : ℂ → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hB : ∀ n v, f n v ≤ K)
    (hT : ∀ v, Tendsto (fun n ↦ f n v) atTop (𝓝 (g v)))
    (hTail : ∀ p > (0:ℝ), ∃ R : ℕ, ∀ᶠ n in atTop, (∫⁻ v in (closedBall 0 (R:ℝ))ᶜ, f n v) ≤ ENNReal.ofReal p) :
    Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(f n v).toReal-(g v).toReal|) atTop (𝓝 0) := by
  let d n v := ENNReal.ofReal |(f n v).toReal-(g v).toReal|
  have hgb v : g v ≤ K := le_of_tendsto (hT v) (.of_forall fun n ↦ hB n v)
  have hn n v : f n v ≠ ⊤ := (hB n v).trans_lt hK.lt_top |>.ne
  have hgn v : g v ≠ ⊤ := (hgb v).trans_lt hK.lt_top |>.ne
  have hd n : Measurable (d n) := (continuous_abs.measurable.comp ((hf n).ennreal_toReal.sub hg.ennreal_toReal)).ennreal_ofReal
  have hsmall n v : d n v ≤ f n v+g v := by
    rw [← ENNReal.ofReal_toReal (hn n v),← ENNReal.ofReal_toReal (hgn v),← ENNReal.ofReal_add
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans_eq (by simp only [abs_of_nonneg ENNReal.toReal_nonneg]))
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  let p := ε.toReal/3
  have hp : 0 < p := div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  obtain ⟨R,hR⟩ := hTail p hp
  let B := closedBall (0:ℂ) (R:ℝ)
  have hM : MeasurableSet B := measurableSet_closedBall
  have hG : (∫⁻ v in Bᶜ, g v) ≤ ENNReal.ofReal p := by
    calc
      _ = ∫⁻ v in Bᶜ, liminf (fun n ↦ f n v) atTop := lintegral_congr (fun v ↦ (hT v).liminf_eq.symm)
      _ ≤ _ := (lintegral_liminf_le hf).trans (liminf_le_of_frequently_le' hR.frequently)
  have hIns : Tendsto (fun n ↦ ∫⁻ v in B, d n v) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ:=volume.restrict B) (fun _ ↦ K+K)
      hd (fun n ↦ ae_of_all _ fun v ↦ (hsmall n v).trans (add_le_add (hB n v) (hgb v)))
      (by rw [lintegral_const,Measure.restrict_apply_univ]; exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hK,hK⟩) (isCompact_closedBall _ _).measure_lt_top.ne)
      (f:=fun _ ↦ (0:ℝ≥0∞)) (ae_of_all _ (fun v ↦ by
        have ht := (ENNReal.continuousAt_toReal (hgn v)).tendsto.comp (hT v)
        have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.sub_const (g v).toReal).abs)
        simpa only [d,Function.comp_def,sub_self,abs_zero,ENNReal.ofReal_zero] using hh))
    simpa only [lintegral_zero] using h
  filter_upwards [hIns.eventually_le_const (ENNReal.ofReal_pos.mpr hp),hR] with n hi ho
  rw [← lintegral_add_compl (d n) hM]
  have hout : (∫⁻ v in Bᶜ, d n v) ≤ ENNReal.ofReal p + ENNReal.ofReal p :=
    (lintegral_mono (hsmall n)).trans ((lintegral_add_left (hf n) g).le.trans (add_le_add ho hG))
  refine (add_le_add hi hout).trans_eq ?_
  rw [← ENNReal.ofReal_add hp.le hp.le,← ENNReal.ofReal_add hp.le (add_nonneg hp.le hp.le),
    show p+(p+p) = ε.toReal by dsimp [p]; ring,ENNReal.ofReal_toReal htop]

theorem tendsto_lintegral_abs_sub_of_closedBall_tight_eventually (f : ℕ → ℂ → ℝ≥0∞) (g : ℂ → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hB : ∀ᶠ n in atTop, ∀ v, f n v ≤ K)
    (hT : ∀ v, Tendsto (fun n ↦ f n v) atTop (𝓝 (g v)))
    (hTail : ∀ p > (0:ℝ), ∃ R : ℕ, ∀ᶠ n in atTop, (∫⁻ v in (closedBall 0 (R:ℝ))ᶜ, f n v) ≤ ENNReal.ofReal p) :
    Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(f n v).toReal-(g v).toReal|) atTop (𝓝 0) := by
  let f' n v := min (f n v) K
  have hgK v : g v ≤ K := le_of_tendsto (hT v) (hB.mono (fun _ hn ↦ hn v))
  have hL := tendsto_lintegral_abs_sub_of_closedBall_tight_bounded f' g
    (fun n ↦ (hf n).min measurable_const) hg hK (fun _ _ ↦ min_le_right _ _) (fun v ↦ by
      simpa only [min_eq_left (hgK v)] using (hT v).min (tendsto_const_nhds (x:=K))) (fun p hp ↦ by
      obtain ⟨R,hR⟩ := hTail p hp
      exact ⟨R,hR.mono (fun n hn ↦ (lintegral_mono (fun v ↦ min_le_left (f n v) K)).trans hn)⟩)
  apply hL.congr'
  filter_upwards [hB] with n hn
  exact lintegral_congr (fun v ↦ by simp only [f',min_eq_left (hn v)])

theorem tendsto_lintegral_abs_sub_of_closedBall_tight (f : ℕ → ℂ → ℝ≥0∞) (g : ℂ → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hB : ∀ n v, f n v ≤ 1)
    (hT : ∀ v, Tendsto (fun n ↦ f n v) atTop (𝓝 (g v)))
    (hTail : ∀ p > (0:ℝ), ∃ R : ℕ, ∀ᶠ n in atTop, (∫⁻ v in (closedBall 0 (R:ℝ))ᶜ, f n v) ≤ ENNReal.ofReal p) :
    Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(f n v).toReal-(g v).toReal|) atTop (𝓝 0) := by
  exact tendsto_lintegral_abs_sub_of_closedBall_tight_bounded f g hf hg ENNReal.one_ne_top hB hT hTail

theorem exists_tendsto_lintegral_abs_sub_crossoverSchurPinTrueDensity
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n)
      (hFin n)).normalize).map (crossoverClosedTangentStatePath 2 (l n))) atTop (𝓝 Q) ∧
      ∀ z w : ℂ, Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(crossoverSchurPinTrueDensity (l n) (W n) (q n) z w v).toReal-
        (crossoverSchurPinLimitDensity Q z w v).toReal|) atTop (𝓝 0) := by
  intro hFin
  obtain ⟨Q,hQ,hT⟩ := exists_tendsto_lintegral_trueFrame_crossoverPositiveSource 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,fun z w ↦ tendsto_lintegral_abs_sub_of_closedBall_tight _ _
    (fun n ↦ measurable_crossoverSchurPinTrueDensity _ _ (hW n) _ z w) (measurable_crossoverSchurPinLimitDensity Q z w)
    (fun n v ↦ crossoverSchurPinTrueDensity_le_one _ _ _ z w v) (fun v ↦ hT !![z,v;0,w]) ?_⟩
  intro p hp
  obtain ⟨R,hR⟩ := exists_eventually_crossoverSchurPinTrueDensity_tail_le q hq₀ hδ hδ' hq hBulk hQL l W
    hL hW hWide hτ hRatio hp
  exact ⟨R,hR.mono (fun _ h ↦ h z w)⟩

end NHBandPoisson
