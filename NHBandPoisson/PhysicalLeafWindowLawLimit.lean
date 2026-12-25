module

public import NHBandPoisson.PhysicalLeafSpectralViews
public import NHBandPoisson.WindowStateMatchingWeakComparison
public import NHBandPoisson.PhysicalLeafBorelCountLimit
public import NHBandPoisson.ProportionalPartitionConditionedWindowLaw

/-! The shared physical marks converge jointly as point configurations
with the spectra on the actual cut paths and both parent matrices. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

open FinitePlanarPoisson

theorem exists_measureReal_finite_countTail_lt {C : Type*} [Fintype C]
    (Q : Measure (C→Fin 1→ℕ)) [IsFiniteMeasure Q] {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ,Q.real {q | ∃ c,M<q c 0}<ε := by
  let E (M : ℕ) := {q : C→Fin 1→ℕ | ∃ c,M<q c 0}
  have hAnti : Antitone E := fun m n hmn q ⟨c,hc⟩ ↦ ⟨c,lt_of_le_of_lt hmn hc⟩
  have hInter : (⋂ M,E M)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    let M := Finset.univ.sup (fun c : C ↦ q c 0)
    obtain ⟨c,hc⟩ := mem_iInter.mp hq M
    exact (not_lt_of_ge (Finset.le_sup (s:=Finset.univ) (f:=fun c : C ↦ q c 0)
      (Finset.mem_univ c))) hc
  have hT := tendsto_measure_iInter_atTop (μ:=Q) (s:=E)
    (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet) hAnti ⟨0,measure_ne_top Q _⟩
  rw [hInter,measure_empty] at hT
  obtain ⟨M,hM⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨M,?_⟩
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top Q (E M)) ENNReal.ofReal_ne_top).mpr hM
  exact h.trans_eq (ENNReal.toReal_ofReal hε.le)

variable {W L : ℕ} {I : Type*} [Fintype I]

def physicalLeafWindowObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z a : ℂ) (B : Set ℂ) (ε : ℝ) (A : BandMatrix W L) (c : PhysicalLeafView I) :
    PlanarVagueMeasure :=
  configuration (physicalLeafWindowStates P e s z a B ε A c)

theorem measurable_physicalLeafWindowObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) :
    Measurable (physicalLeafWindowObservation (W:=W) P e s z a B ε) :=
  Measurable.of_eval fun c ↦ continuous_configuration.measurable.comp
    ((measurable_pi_apply c).comp (measurable_physicalLeafWindowStates P e s z a hB ε))

theorem ringOpenLeafWindowStates_count_eq (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (A : BandMatrix W L) (c : Option (Option I)) :
    (ringOpenLeafWindowStates P e s z B A c).1=
      planarVagueWindowCount B (ringOpenPartitionConfiguration P e s z A c) := by
  rw [ringOpenLeafWindowStates,windowState_count,← ofFinite_ringOpenPartitionViewEigenvalues]
  exact (planarVagueWindowCountVector_ofFinite (ringOpenPartitionViewEigenvalues P e s z A c)
    (fun _ : Fin 1 ↦ B) (fun _ ↦ hB) 0).symm

universe u

def BulkPeriodicPhysicalLeafWindowLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,∀ hB : MeasurableSet B,Bornology.IsBounded B →
            ∀ a : ℂ,a∉B →
              let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let ε n := poissonLocalizationTolerance (W n) (W n*L n)
              Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
                (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n))) atTop
                (𝓝 (((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies))

set_option maxHeartbeats 2600000 in
theorem bulkPeriodicPhysicalLeafWindowLawLimit_of_matching_and_windowLaws
    (hMatch : BulkPeriodicPhysicalLeafMatching.{u})
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u})
    (hLaws : BulkProportionalPartitionBorelWindowLaws.{u}) :
    BulkPeriodicPhysicalLeafWindowLawLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz B hB hBb a ha s ε
  let C := Option (Option I)
  let μ n := matrixLaw (W n) (L n)
  let T n := ringOpenLeafWindowStates (W:=W n) (P n) (e n) (s n) (z n) B
  let X n := physicalLeafWindowStates (W:=W n) (P n) (e n) (s n) (z n) a B (ε n)
  let Y n := appendLeafCopies (I:=I) ∘ T n
  have hx n : Measurable (X n) := measurable_physicalLeafWindowStates (P n) (e n) (s n) (z n) a hB (ε n)
  have hAp := (continuous_appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)).measurable
  have hStateAp : Measurable (appendLeafCopies (I:=I) (X:=State)) := by
    apply Measurable.of_eval
    intro c
    rcases c with c | ⟨b,i⟩
    · exact measurable_pi_apply c
    · exact measurable_pi_apply (some (some i))
  have hy n : Measurable (Y n) := hStateAp.comp
    (measurable_ringOpenLeafWindowStates (P n) (e n) (s n) (z n) hB)
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  have hXR n (A : BandMatrix (W n) (L n)) c j
      (hj : j∈Finset.range (X n A c).1) : (X n A c).2 j∈closedBall (0:ℂ) R :=
    ball_subset_closedBall (hBR (physicalLeafWindowStates_activeMarks_mem (P n) (e n) (s n) (z n) a
      hB (ε n) A c j hj))
  have hYR n (A : BandMatrix (W n) (L n)) c j
      (hj : j∈Finset.range (Y n A c).1) : (Y n A c).2 j∈closedBall (0:ℂ) R := by
    apply ball_subset_closedBall
    apply hBR
    rcases c with c | ⟨b,i⟩
    · exact windowState_activeMarks_mem hB _ j hj
    · exact windowState_activeMarks_mem hB _ j hj
  have hM (r : ℝ) (hr : 0<r) :
      Tendsto (fun n ↦ (μ n).real {A | ¬∀ c,MatchesWithin r (X n A c) (Y n A c)}) atTop (𝓝 0) := by
    have h := hMatch δ hδ hδ' W L hW hL hN hScale I P e p hp z hz B hB hBb r hr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
    apply Eventually.of_forall
    intro n
    have hN₁ : 1<W n*L n :=
      (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
    have hε : ε n<1/2 := (poissonLocalizationTolerance_pos_lt_half (hW n) hN₁).2
    have hSub : ∀ᵐ A ∂μ n,A∈{A | ¬∀ c,MatchesWithin r (X n A c) (Y n A c)} →
        A∈{A | ¬HasPhysicalLeafMatching (P n) (s n) (z n) B (ε n) r A} := by
      filter_upwards [ae_charpoly_separable (ℓ:=L n) (hW n),
        ae_charpoly_adjoint_separable (W n) (L n) (hW n)] with A hA hA' hBad hOk
      exact hBad (matchesWithin_physicalLeafWindowStates_appendLeafCopies
        (P n) (e n) (s n) (z n) hB ha hε hr.le A hA hA' hOk)
    exact ENNReal.toReal_mono (measure_ne_top (μ n) _) (measure_mono_ae hSub)
  have hTight (η : ℝ) (hη : 0<η) :
      ∃ M : ℕ,∀ᶠ n in atTop,(μ n).real {A | ∃ c,M<(Y n A c).1}<η := by
    let B₁ (_ : Fin 1) := B
    let G n := familyWindowCountVector B₁ ∘ ringOpenPartitionConfiguration (W:=W n) (P n) (e n) (s n) (z n)
    let Q := ((proportionalRingOpenPartitionPoissonLaw p : Measure (C→PlanarVagueMeasure)).map
      (familyWindowCountVector B₁))
    have hObs := measurable_familyWindowCountVector (K:=C) B₁ (fun _ ↦ hB)
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
    obtain ⟨M,hM⟩ := exists_measureReal_finite_countTail_lt Q (show 0<η/2 by positivity)
    refine ⟨M,?_⟩
    let E := {q : C→Fin 1→ℕ | ∃ c,M<q c 0}
    have hTV := hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz 1 B₁ (fun _ ↦ hB) (fun _ ↦ hBb)
    filter_upwards [Metric.tendstoUniformly_iff.mp hTV (η/2) (by positivity)] with n hn
    have hGeq (A : BandMatrix (W n) (L n)) c : (T n A c).1=G n A c 0 :=
      ringOpenLeafWindowStates_count_eq (P n) (e n) (s n) (z n) hB A c
    have he : {A : BandMatrix (W n) (L n) | ∃ c,M<(Y n A c).1}=G n ⁻¹' E := by
      ext A
      constructor
      · rintro ⟨c,hc⟩
        rcases c with c | ⟨b,i⟩
        · exact ⟨c,(hGeq A c) ▸ hc⟩
        · exact ⟨some (some i),(hGeq A (some (some i))) ▸ hc⟩
      · rintro ⟨c,hc⟩
        exact ⟨Sum.inl c,(hGeq A c).symm ▸ hc⟩
    have hMeasG : Measurable (G n) := hObs.comp
      (measurable_ringOpenPartitionConfiguration (P n) (e n) (s n) (z n))
    have hMap : (μ n).map (G n)=
        ((ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
          Measure (C→PlanarVagueMeasure)).map (familyWindowCountVector B₁)) :=
      map_ringOpenPartitionConfiguration_windowCountVector (P n) (e n) (s n) (z n) (fun _ ↦ hB)
    have h := hn E
    rw [← hMap,Real.dist_eq,abs_sub_comm,measureReal_def ((μ n).map _),
      Measure.map_apply hMeasG MeasurableSet.of_discrete,← measureReal_def,← he] at h
    linarith only [(abs_lt.mp h).2,hM]
  let Z n (A : BandMatrix (W n) (L n)) (c : PhysicalLeafView I) := configuration (Y n A c)
  have hzM n : Measurable (Z n) := Measurable.of_eval fun c ↦
    continuous_configuration.measurable.comp ((measurable_pi_apply c).comp (hy n))
  let Target := (((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies)
  have hZ : Tendsto (fun n ↦ observationLaw (μ n) (hzM n)) atTop (𝓝 Target) := by
    have hBase := (hLaws δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz B hB hBb).1
    have hLift := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hBase
      (continuous_appendLeafCopies (I:=I) (X:=PlanarVagueMeasure))
    have hEq n : observationLaw (μ n) (hzM n)=
        (((ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)).map (restrictSpectralViews B)).map appendLeafCopies) := by
      apply ProbabilityMeasure.toMeasure_injective
      have hZeq : Z n=appendLeafCopies ∘ restrictSpectralViews B ∘ ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) := by
        funext A c
        have hConfig := configuration_ringOpenLeafWindowStates (P n) (e n) (s n) (z n) hB A
        rcases c with c | ⟨b,i⟩
        · exact congrFun hConfig c
        · exact congrFun hConfig (some (some i))
      change (μ n).map (Z n)=
        ((((μ n).map (ringOpenPartitionConfiguration (P n) (e n) (s n) (z n))).map
          (restrictSpectralViews B)).map appendLeafCopies)
      rw [hZeq,Measure.map_map hAp (measurable_restrictSpectralViews hB),
        Measure.map_map (hAp.comp (measurable_restrictSpectralViews hB))
          (measurable_ringOpenPartitionConfiguration (P n) (e n) (s n) (z n))]
      rfl
    simpa only [hEq] using hLift
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hDiff := tendsto_sub_integral_of_windowStateMatching μ X Y hx hy hR.le hXR hYR hM hTight F
  have hRef := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hZ F
  have hI n : (∫ x,F x ∂observationLaw (μ n) (hzM n))=∫ A,F (Z n A) ∂μ n :=
    integral_map (hzM n).aemeasurable F.continuous.measurable.aestronglyMeasurable
  simp_rw [hI] at hRef
  have hSource n : (∫ x,F x ∂observationLaw (μ n)
      (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)))=
      ∫ A,F (fun c ↦ configuration (X n A c)) ∂μ n :=
    integral_map (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  have hTogether : Tendsto (fun n ↦ ∫ A,F (fun c ↦ configuration (X n A c)) ∂μ n) atTop
      (𝓝 (∫ q,F q ∂Target)) := by
    simpa only [Z,sub_add_cancel,zero_add] using hDiff.add hRef
  exact hTogether.congr' (Eventually.of_forall fun n ↦ (hSource n).symm)

end NHBandPoisson
