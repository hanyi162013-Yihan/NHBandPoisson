module

public import NHBandPoisson.CrossoverRankOneLatticeProfile

/-! The Palm profile limit uses the linear interpolation of the
actual lattice-scaled block masses. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

open PlanarPoissonSample

local notation "P" => C(unitInterval,ℝ)

theorem ae_crossoverBrownianBridgePathLaw_periodic (T : ℝ) :
    ∀ᵐ f ∂(crossoverBrownianBridgePathLaw T : Measure P), f 1=f 0 := by
  let S (c : ℝ) (f : P) := c • f
  have hS (c : ℝ) : Continuous (S c) := continuous_id.const_smul c
  let R (f : P) := S (Real.sqrt (2*T/3)) (S (quadraticRingBridgeScale 0) (unitIntervalBridge f))
  have hR : Continuous R := (hS _).comp ((hS _).comp continuous_unitIntervalBridge)
  have hMeas : MeasurableSet {f : P | f 1=f 0} :=
    measurableSet_eq_fun (continuous_eval_const 1).measurable (continuous_eval_const 0).measurable
  have hLaw : (crossoverBrownianBridgePathLaw T : Measure P)=
      (poissonSwitchBrownianPathLaw : Measure P).map R := by
    unfold crossoverBrownianBridgePathLaw
    rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
    unfold poissonSwitchBrownianBridgePathLaw
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (hS _).measurable continuous_unitIntervalBridge.measurable,
      Measure.map_map (hS _).measurable ((hS _).comp continuous_unitIntervalBridge).measurable]
    rfl
  rw [hLaw,ae_map_iff hR.measurable.aemeasurable hMeas]
  filter_upwards [ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf
  simp [R,S,hf]

theorem crossoverRankOneContinuumWindingIntegral_close_eq (T : ℝ) (g : P → ℂ) :
    crossoverRankOneContinuumWindingIntegral T
      (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 (closeRingLogProfile p.1))) =
    crossoverRankOneContinuumWindingIntegral T
      (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) := by
  unfold crossoverRankOneContinuumWindingIntegral
  apply tsum_congr
  intro m
  congr 1
  apply integral_congr_ae
  let B := crossoverBrownianBridgePathLaw T
  let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
  have hSet : MeasurableSet {p : P × P | p.1 1=p.1 0} :=
    measurableSet_eq_fun (((continuous_eval_const 1).comp continuous_fst).measurable)
      (((continuous_eval_const 0).comp continuous_fst).measurable)
  have hAE : ∀ᵐ p : P × P ∂((B : Measure P).prod (Bm : Measure P)), p.1 1=p.1 0 := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [ae_crossoverBrownianBridgePathLaw_periodic T] with f hf
    exact ae_of_all _ fun _ ↦ hf
  change ∀ᵐ p : P × P ∂((B : Measure P).prod (Bm : Measure P)), _
  filter_upwards [hAE] with p hp
  rw [closeRingLogProfile_eq p.1 hp]

def crossoverRankOnePinnedLatticeWindingIntegral (l k : ℕ) (a : ℂ) (g : P → ℂ) : ℂ :=
  crossoverRankOnePinnedWindingIntegral l k a
    (fun f ↦ g (crossoverRankOneLatticeMassFromProfile (l+1) f))

set_option maxHeartbeats 1800000 in
theorem crossoverRankOneExactRadialWindingIntegral_lattice {l : ℕ} (ρ : ℝ) (k : ℕ) (a : ℂ)
    (g : P → ℂ) :
    crossoverRankOneExactRadialWindingIntegral (l:=l) ρ k a
      (fun p ↦ g (crossoverRankOneLatticeMassFromLog (l+1) p.1)) =
    crossoverRankOneExactRadialWindingIntegral (l:=l) ρ k a
      (fun p ↦ g (crossoverRankOneLatticeMassFromProfile (l+1) (unitIntervalNormalizedExponentialPath 1 p.1))) := by
  unfold crossoverRankOneExactRadialWindingIntegral
  apply tsum_congr
  intro m
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  unfold crossoverRankOneCutRegularTest
  let p := (crossoverRankOneReferencePathPair (‖a‖^2) ((k+1:ℕ):ℝ) m x).1
  have hp : p 1=p 0 := by
    unfold p crossoverRankOneReferencePathPair crossoverRankOneScalarReferencePath
    rw [ringIncrementPathReadout_one,ringIncrementPathReadout_zero]
  dsimp only
  rw [crossoverRankOneLatticeMassFromProfile_eq_of_periodic_log _ hp]

set_option maxHeartbeats 2100000 in
theorem exists_tendsto_crossoverRankOnePinnedLatticePalmIntegral
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    ∃ d : ℝ, 0<d ∧ ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
      Tendsto (fun n ↦ crossoverRankOnePinnedLatticeWindingIntegral (l n) (k n) (a n) g)
        atTop (𝓝 ((d:ℂ)*(∫ p, g p ∂crossoverRankOnePalmProfileLaw T))) := by
  intro T
  let A := τ+1
  have hA₀ : 0≤A := by unfold A; positivity
  have hAs : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A*(k n+1:ℝ) := by
    filter_upwards [hAspect.eventually_le_const (lt_add_one τ)] with n hn
    have hW : 0<((k n+1:ℕ):ℝ) := by positivity
    simpa only [A,Nat.cast_add,Nat.cast_one] using (div_le_iff₀ hW).mp hn
  obtain ⟨r₀,hr₀,H₀⟩ := exists_tendsto_crossoverRankOnePinnedWindingDifference
    hδ hδ₁ hA₀ l k a hk hLen hBulk hAs
  obtain ⟨r₁,hr₁,N,H₁⟩ := exists_crossoverRankOnePhysicalRegularWindingIntegral_eq hδ hδ₁
  obtain ⟨r,c,hr,hc,H⟩ := exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  let ρ := min r (min r₀ r₁)
  have hρ : 0<ρ := lt_min hr (lt_min hr₀ hr₁)
  let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
  let d := Real.exp z*c
  let S := 3*τ/(2*(1-‖a₀‖^2))
  have hS : 0<S := div_pos (mul_pos (by norm_num) hτ) (mul_pos (by norm_num) (hδ.trans_le hA))
  have hT : 0<T := Real.toNNReal_pos.mpr hS
  have hTS : (T:ℝ)=S := Real.coe_toNNReal _ hS.le
  refine ⟨d,mul_pos (Real.exp_pos _) hc,?_⟩
  intro g hg M hM hBd
  let L (n : ℕ) := l n+1
  let u (n : ℕ) (f : P) := g (crossoverRankOneLatticeMassFromProfile (L n) f)
  let φ (n : ℕ) (p : P × P) := g (crossoverRankOneLatticeMassFromLog (L n) p.1)
  let ψ (p : P × P) := g (unitIntervalNormalizedExponentialPath 1 (closeRingLogProfile p.1))
  have hL (n : ℕ) : 0<L n := Nat.succ_pos _
  have hLf : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hu (n : ℕ) : Measurable (u n) := hg.measurable.comp (measurable_crossoverRankOneLatticeMassFromProfile (hL n))
  have hφ (n : ℕ) : Measurable (φ n) :=
    (hg.comp ((continuous_crossoverRankOneLatticeMassFromLog (hL n)).comp continuous_fst)).measurable
  have hψ : Continuous ψ := hg.comp (((continuous_unitIntervalNormalizedExponentialPath 1).comp
    continuous_closeRingLogProfile).comp continuous_fst)
  have hSeq (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
      {p : ℕ → P × P} {p₀ : P × P} (hp : Tendsto p atTop (𝓝 p₀)) :
      Tendsto (fun n ↦ φ (σ n) (p n)) atTop (𝓝 (ψ p₀)) :=
    (hg.tendsto _).comp (tendsto_crossoverRankOneLatticeMassFromLog (L ∘ σ)
      (fun n ↦ hL (σ n)) (hLf.comp hσ) ((continuous_fst.tendsto _).comp hp))
  have h := H hρ (min_le_left _ _) φ ψ hφ hψ hSeq hM (fun _ _ ↦ hBd _)
  change Tendsto (fun n ↦ crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n) (φ n))
    atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral S ψ)) at h
  rw [show crossoverRankOneContinuumWindingIntegral S ψ=_
    from crossoverRankOneContinuumWindingIntegral_close_eq S g,← hTS,
    crossoverRankOneContinuumWindingIntegral_eq_palmProfileLaw T hT g hg hM hBd,
    ← Complex.ofReal_exp,← Complex.ofReal_mul] at h
  have hReg : Tendsto (fun n ↦ crossoverRankOnePhysicalRegularWindingIntegral (l n) ρ (k n) (a n) (u n))
      atTop (𝓝 ((d:ℂ)*(∫ p, g p ∂crossoverRankOnePalmProfileLaw T))) := by
    refine h.congr' ?_
    filter_upwards [(tendsto_atTop.1 hk) N] with n hn
    rw [H₁ (k n) hn (l n) (hLen n) (a n) (hBulk n) ρ
      ((min_le_right _ _).trans (min_le_right _ _)) (u n) (hu n)]
    exact crossoverRankOneExactRadialWindingIntegral_lattice ρ (k n) (a n) g
  have hErr := H₀ hρ ((min_le_right _ _).trans (min_le_left _ _)) u hu hM (fun _ _ ↦ hBd _)
  have hOut := hReg.add hErr
  rw [add_zero] at hOut
  refine hOut.congr fun n ↦ ?_
  unfold crossoverRankOnePinnedLatticeWindingIntegral
  rw [add_comm,sub_add_cancel]

theorem exists_tendsto_crossoverRankOnePinnedLatticePalmProfile
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    let F (n : ℕ) (g : P → ℂ) := crossoverRankOnePinnedLatticeWindingIntegral (l n) (k n) (a n) g
    ∃ d : ℝ, 0<d ∧ Tendsto (fun n ↦ F n (fun _ ↦ 1)) atTop (𝓝 (d:ℂ)) ∧
      ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
        Tendsto (fun n ↦ F n g/F n (fun _ ↦ 1)) atTop
          (𝓝 (∫ p, g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T F
  obtain ⟨d,hd,H⟩ := exists_tendsto_crossoverRankOnePinnedLatticePalmIntegral
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  have hT : 0<T := Real.toNNReal_pos.mpr (div_pos (mul_pos (by norm_num) hτ)
    (mul_pos (by norm_num) (hδ.trans_le hA)))
  let : IsProbabilityMeasure (crossoverRankOnePalmProfileLaw T) :=
    isProbabilityMeasure_crossoverRankOnePalmProfileLaw hT
  have hU := H (fun _ ↦ 1) continuous_const zero_le_one (fun _ ↦ by simp)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at hU
  refine ⟨d,hd,hU,?_⟩
  intro g hg M hM hBd
  have hdc : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h := (H g hg hM hBd).div hU hdc
  rwa [mul_div_cancel_left₀ _ hdc] at h

end NHBandPoisson
