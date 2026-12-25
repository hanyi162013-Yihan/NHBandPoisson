module

public import NHBandPoisson.PoissonGuardedSwitchLocalization
public import NHBandPoisson.TwoPoissonRestrictionCoupling

/-! The covariance with a local insertion score is exactly the
guard probability times the two central count probabilities. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw appendState finiteSwitchCountReal measurable_finiteSwitchCountReal)

set_option maxHeartbeats 8000000 in
theorem covariance_poissonLineSwitchCountReal_guardedSwitchScore (n : ℕ) {c : ℝ}
    (hc : 2 < c) (hcn : c+2 < (n:ℝ)) :
    cov[poissonLineSwitchCountReal (n:ℝ),guardedSwitchScore c;law] =
      guardedSwitchSmallCountLaw.real {0} * guardedSwitchSmallCountLaw.real {1} *
        law.real (guardedSwitchGuardEvent c) := by
  classical
  let E := guardedSwitchExterior (n:ℝ) c
  let A := guardedSwitchActive c
  let μ := stateLaw (volume.restrict E)
  let ν := stateLaw (volume.restrict A)
  let X := poissonLineSwitchCountReal (n:ℝ)
  let G := guardedSwitchGuardEvent c
  let K := guardedSwitchFiniteGuardEvent c
  let J := K.indicator (fun _ ↦ (1:ℝ))
  let H := K.indicator (finiteSwitchCountReal (n:ℝ))
  let f (q : FinitePlanarPoisson.State × FinitePlanarPoisson.State) :=
    finiteSwitchCountReal (n:ℝ) (appendState q.2 q.1)
  let F (q : FinitePlanarPoisson.State × FinitePlanarPoisson.State) :=
    (Prod.fst ⁻¹' K).indicator f q
  let A₀ : Set FinitePlanarPoisson.State := Prod.fst ⁻¹' {0}
  let A₁ : Set FinitePlanarPoisson.State := Prod.fst ⁻¹' {1}
  have hc₀ : 0 ≤ c := by linarith
  have hcN : c < (n:ℝ) := by linarith
  have hE : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  have hEb : Bornology.IsBounded E := isBounded_ball.subset sdiff_subset
  have hA : MeasurableSet A := measurableSet_ball
  have hAb : Bornology.IsBounded A := isBounded_ball
  have hD : Disjoint E A := Set.disjoint_left.mpr (fun _ hE hA ↦ hE.2 hA)
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict E) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hEb
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict A) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hAb
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stateLaw (volume.restrict E)))
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (stateLaw (volume.restrict A)))
  have hCountLaw : ν.map Prod.fst = guardedSwitchSmallCountLaw := by
    change (stateLaw (volume.restrict A)).map Prod.fst = _
    rw [stateLaw, (measurePreserving_fst (μ:=poissonMeasure (FinitePlanarPoisson.rate (volume.restrict A)))
      (ν:=Measure.infinitePi (fun _ : ℕ ↦ FinitePlanarPoisson.positions (volume.restrict A)))).map_eq,
      FinitePlanarPoisson.rate,Measure.restrict_apply_univ]
    exact poissonMeasure_volume_smallBall (c:ℂ)
  have hCountReal (k : ℕ) : ν.real (Prod.fst ⁻¹' {k}) = guardedSwitchSmallCountLaw.real {k} := by
    rw [measureReal_def,← Measure.map_apply measurable_fst (measurableSet_singleton k),hCountLaw]
    rfl
  obtain ⟨P,hP,hQ,hCfg⟩ := exists_twoPoissonRestrictionCoupling hE hA hEb hAb hD
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  let τ : MeasurePreserving Prod.snd P (μ.prod ν) := ⟨measurable_snd,hQ⟩
  let υ : MeasurePreserving (fun w ↦ w.2.1) P μ := (measurePreserving_fst (μ:=μ) (ν:=ν)).comp τ
  have hX : Measurable X := (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal
  have hK : MeasurableSet K := measurableSet_guardedSwitchFiniteGuardEvent c
  have hG : MeasurableSet G := measurableSet_guardedSwitchGuardEvent c
  have hJ : Measurable J := measurable_const.indicator hK
  have hH : Measurable H := (measurable_finiteSwitchCountReal _).indicator hK
  have hf : Measurable f :=
    (measurable_finiteSwitchCountReal _).comp
      (FinitePlanarPoisson.measurable_appendState.comp (measurable_snd.prodMk measurable_fst))
  have hF : Measurable F := hf.indicator (hK.preimage measurable_fst)
  have hFOn (q : FinitePlanarPoisson.State × FinitePlanarPoisson.State) (h : q.1 ∈ K) :
      F q = f q := indicator_of_mem (show q ∈ Prod.fst ⁻¹' K from h) f
  have hFOff (q : FinitePlanarPoisson.State × FinitePlanarPoisson.State) (h : q.1 ∉ K) :
      F q = 0 := indicator_of_notMem (show q ∉ Prod.fst ⁻¹' K from h) f
  have h₀ : MeasurableSet A₀ := (measurableSet_singleton _).preimage measurable_fst
  have h₁ : MeasurableSet A₁ := (measurableSet_singleton _).preimage measurable_fst
  have hEvent : ∀ᵐ w ∂P, w.1 ∈ G ↔ w.2.1 ∈ K := hCfg.mono fun _ h ↦
    mem_guardedSwitchGuardEvent_iff_of_restriction hc₀ hcN.le h.1
  have hCount : ∀ᵐ w ∂P, w.2.2.1 = borelWindowCount A w.1 := hCfg.mono fun _ h ↦
    count_active_finiteState_eq_borelWindowCount h.2
  have hLocal : ∀ᵐ w ∂P, F w.2 = G.indicator X w.1 := by
    filter_upwards [hCfg,hEvent,π.quasiMeasurePreserving.ae (ae_distinct_radialSpectralPoint_distances 0),
      π.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint,
      π.quasiMeasurePreserving.ae ae_poissonLineSwitchObservation_measure_eq_count] with w hC hEv hRad hAtoms hObs
    by_cases h : w.1 ∈ G
    · rw [indicator_of_mem h,hFOn w.2 (hEv.mp h)]
      exact (poissonLineSwitchCountReal_eq_finiteSwitchCountReal_of_guards hc₀ hcN hRad hAtoms hObs
        (appendState_configuration_eq_restrict_guardedSwitchTruncation hc₀ hcN.le hC.1 hC.2) h).symm
    · exact (hFOff w.2 (fun hW ↦ h (hEv.mpr hW))).trans (indicator_of_notMem h X).symm
  have hBase : ∀ᵐ q ∂μ.prod ν, q.2 ∈ A₀ → F q = H q.1 := by
    apply ae_of_all
    rintro ⟨q,k,b⟩ hk
    change k = 0 at hk
    subst k
    by_cases h : q ∈ K
    · rw [hFOn (q,(0,b)) h,show H q = _ from indicator_of_mem h _]
      exact FinitePlanarPoisson.finiteSwitchCountReal_append_zero _ b q
    · exact (hFOff (q,(0,b)) h).trans (indicator_of_notMem h (finiteSwitchCountReal _)).symm
  have hUp : ∀ᵐ q ∂μ.prod ν, q.2 ∈ A₁ → F q = H q.1+J q.1 := by
    have hEq : {q | q.2 ∈ A₁ → F q = H q.1+J q.1} =
        (Prod.snd ⁻¹' A₁)ᶜ ∪ {q | F q = H q.1+J q.1} := by
      ext q
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
    have hMeas : MeasurableSet {q | q.2 ∈ A₁ → F q = H q.1+J q.1} := by
      rw [hEq]
      exact (h₁.preimage measurable_snd).compl.union
        (measurableSet_eq_fun hF ((hH.add hJ).comp measurable_fst))
    rw [← hQ]
    apply (ae_map_iff measurable_snd.aemeasurable hMeas).mpr
    filter_upwards [hCfg,π.quasiMeasurePreserving.ae (ae_distinct_radialSpectralPoint_distances 0),
      π.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint] with w hC hRad hAtoms
    rcases w with ⟨p,q,k,b⟩
    intro hCount
    change k = 1 at hCount
    subst k
    have hI : Injective (radialSpectralPoint p) := fun _ _ h ↦ hRad (congrArg (fun z : ℂ ↦ dist z 0) h)
    by_cases h : q ∈ K
    · obtain ⟨l,j,hl,hj,hFar⟩ := exists_guardedSwitchFiniteGuards h (fun i hM ↦ by
        have hQ := (finiteActiveLabels_of_restrictedConfiguration p q E hI hAtoms hC.1).2
        have hi : q.2 i.val ∈ range (radialSpectralPoint p) ∩ E := hQ ▸ mem_range_self i
        exact hi.2.2 hM)
      have hMid : b 0 ∈ A := by
        have he := (finiteActiveLabels_of_restrictedConfiguration p (1,b) A hI hAtoms hC.2).2
        exact ((he ▸ mem_range_self (0:Fin 1)) : b 0 ∈ range (radialSpectralPoint p) ∩ A).2
      have hI₀ := injective_originDistance_of_restrictedConfiguration p q E hRad hAtoms hC.1
      have hI₁ := injective_originDistance_of_restrictedConfiguration p (appendState (1,b) q)
        (guardedSwitchTruncation (n:ℝ)) hRad hAtoms
        (appendState_configuration_eq_restrict_guardedSwitchTruncation hc₀ hcN.le hC.1 hC.2)
      rw [hFOn (q,(1,b)) h,
        show H q = _ from indicator_of_mem h _,show J q = 1 from indicator_of_mem h _]
      exact FinitePlanarPoisson.finiteSwitchCountReal_append_one _ c b q (by linarith) hcn hI₀ hI₁ hMid hl hj hFar
    · rw [hFOff (q,(1,b)) h,show H q = 0 from indicator_of_notMem h _,
        show J q = 0 from indicator_of_notMem h _,add_zero]
  have hXL := memLp_poissonLineSwitchCountReal_nat n
  have hInt : Integrable F (μ.prod ν) := by
    apply (τ.integrable_comp hF.aestronglyMeasurable).mp
    exact (π.integrable_comp_of_integrable ((hXL.integrable (by norm_num)).indicator hG)).congr (hLocal.mono (fun _ hw ↦ hw.symm))
  have hJmean : (∫ q, J q ∂μ) = law.real G := by
    calc
      _ = ∫ w, J w.2.1 ∂P := by rw [← υ.map_eq,integral_map υ.measurable.aemeasurable hJ.aestronglyMeasurable]
      _ = ∫ w, G.indicator (fun _ ↦ (1:ℝ)) w.1 ∂P := by
        apply integral_congr_ae
        filter_upwards [hEvent] with w hw
        simp only [J,Set.indicator,hw]
      _ = ∫ p, G.indicator (fun _ ↦ (1:ℝ)) p ∂law := by
        rw [← π.map_eq,integral_map π.measurable.aemeasurable (measurable_const.indicator hG).aestronglyMeasurable]
      _ = _ := by rw [integral_indicator hG,setIntegral_const,smul_eq_mul,mul_one]
  let S := insertionScore ν A₀ A₁
  have hS := measurable_insertionScore ν h₀ h₁
  have hProd : ∀ᵐ w ∂P, X w.1 * guardedSwitchScore c w.1 = F w.2 * S w.2.2 := by
    filter_upwards [hLocal,hCount] with w hL hC
    unfold guardedSwitchScore guardedSwitchScoreFromCounts S insertionScore
    by_cases h : w.1 ∈ G
    · have hmem : guardedSwitchWindowCounts c w.1 ∈ guardedSwitchGuardPattern := h
      rw [indicator_of_mem hmem,hL,indicator_of_mem h]
      simp only [A₀,A₁,hCountReal]
      have hC' : w.2.2.1 = guardedSwitchWindowCounts c w.1 3 := hC
      simp only [Set.indicator,mem_preimage,hC']
    · have hm : guardedSwitchWindowCounts c w.1 ∉ guardedSwitchGuardPattern := h
      rw [indicator_of_notMem hm,hL,indicator_of_notMem h,mul_zero,zero_mul]
  have hScore : MemLp (guardedSwitchScore c) 2 law := by
    refine (memLp_const (1:ℝ)).mono' (measurable_guardedSwitchScore c).aestronglyMeasurable ?_
    exact ae_of_all _ (fun p ↦ by simpa only [Real.norm_eq_abs] using abs_guardedSwitchScore_le_one c p)
  have hA₀ : ν A₀ ≠ 0 := (fun h ↦ (guardedSwitchSmallCountLaw_real_singleton_pos 0).ne'
    ((hCountReal 0).symm.trans (by change (ν A₀).toReal = 0; rw [h,ENNReal.toReal_zero])))
  rw [covariance_eq_sub hXL hScore,integral_guardedSwitchScore_eq_zero,mul_zero,sub_zero]
  calc
    _ = ∫ w, X w.1 * guardedSwitchScore c w.1 ∂P := by
      rw [← π.map_eq,integral_map π.measurable.aemeasurable (hX.mul (measurable_guardedSwitchScore c)).aestronglyMeasurable]
      rfl
    _ = ∫ w, F w.2 * S w.2.2 ∂P := integral_congr_ae hProd
    _ = ∫ q, F q * S q.2 ∂μ.prod ν := by
      rw [← τ.map_eq]
      exact (integral_map τ.measurable.aemeasurable
        (f:=fun q ↦ F q*S q.2) (hF.mul (hS.comp measurable_snd)).aestronglyMeasurable).symm
    _ = _ := by
      rw [integral_mul_insertionScore hInt ((integrable_const _).indicator hK) h₀ h₁ hA₀ hBase hUp]
      rw [hJmean,show ν.real A₀ = _ from hCountReal 0,show ν.real A₁ = _ from hCountReal 1]

end NHBandPoisson.PlanarPoissonSample
