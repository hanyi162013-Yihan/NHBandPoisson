module

public import NHBandPoisson.CrossoverRankOneSchurConstraint
public import NHBandPoisson.CrossoverRankOneSchurDetMoment
public import NHBandPoisson.CrossoverRankOnePinnedLatticePalm

/-! The principal Haar winding charts and the charts used in the
pinned asymptotic integral agree up to Lebesgue-null hyperplanes. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ
local notation "Z" => Fin l → ℝ × ℝ
local notation "P" => C(unitInterval,ℝ)

private theorem ae_sum_ne_volume (hl : 0<l) (c : ℝ) :
    ∀ᵐ x : V ∂volume, (∑ i,x i) ≠ c := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let X := Fin n → ℝ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have hSum (x : Fin (n+1) → ℝ) : (∑ i,x i)=(e x).1+∑ j,(e x).2 j := by
    rw [Fin.sum_univ_succ]
    congr 1
  have hSet : MeasurableSet {p : ℝ × X | p.1+∑ j,p.2 j ≠ c} := by
    apply (measurableSet_eq_fun ?_ measurable_const).compl
    exact measurable_fst.add (Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_pi_apply j).comp measurable_snd)
  have hAE : ∀ᵐ p : ℝ × X ∂(volume : Measure ℝ).prod volume, p.1+∑ j,p.2 j ≠ c := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    apply (Measure.ae_ae_comm hSet).mpr
    apply ae_of_all
    intro y
    have hNull : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c-∑ j,y j :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hNull] with t ht
    exact fun h ↦ ht (by linarith only [h])
  filter_upwards [he.quasiMeasurePreserving.ae hAE] with x hx
  simpa only [hSum] using hx

theorem ae_crossoverRankOneRealWindingArray_ne_neg_pi (hl : 0<l) (m : ℤ) :
    ∀ᵐ y : V ∂volume, ∀ i, crossoverRankOneRealWindingArray m y i ≠ -Real.pi := by
  rw [ae_all_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · filter_upwards [ae_sum_ne_volume hl (2*Real.pi*(m:ℝ)+Real.pi)] with y hy
    simp only [crossoverRankOneRealWindingArray,Fin.snoc_last]
    exact fun h ↦ hy (by linarith only [h])
  · rw [MeasureTheory.volume_pi]
    simpa only [crossoverRankOneRealWindingArray,Fin.snoc_castSucc] using
      Measure.ae_eval_ne (fun _ : Fin l ↦ (volume : Measure ℝ)) j (-Real.pi)

theorem ae_crossoverRankOneOpenWindingChart_iff (hl : 0<l) (m : ℤ) :
    ∀ᵐ y : V ∂volume, (y ∈ crossoverRankOneOpenWindingChart m) ↔
      ∀ i, |crossoverRankOneRealWindingArray m y i|≤Real.pi := by
  filter_upwards [ae_crossoverRankOneRealWindingArray_ne_neg_pi hl m] with y hy
  change (∀ i, crossoverRankOneRealWindingArray m y i∈Ioc (-Real.pi) Real.pi) ↔ _
  constructor
  · intro h i
    exact abs_le.mpr ⟨(h i).1.le,(h i).2⟩
  · intro h i
    exact ⟨lt_of_le_of_ne (abs_le.mp (h i)).1 (Ne.symm (hy i)),(abs_le.mp (h i)).2⟩

theorem logMassIncrements_normalized_pinnedProfileMass (x : V) :
    logMassIncrements (Real.log ∘ normalizeCoordinateWeights (pinnedProfileMass x))=
      (pinnedIncrementEquiv l x).val := by
  let D := ∑ i : J,pinnedProfileMass x i
  have hD : 0<D := Finset.sum_pos (fun i _ ↦ by rw [pinnedProfileMass_eq_exp]; positivity)
    Finset.univ_nonempty
  have hLog (i : J) : Real.log (normalizeCoordinateWeights (pinnedProfileMass x) i)=
      pinnedRealProfile x i-Real.log D := by
    change Real.log (pinnedProfileMass x i/D)=_
    rw [pinnedProfileMass_eq_exp,Real.log_div (Real.exp_pos _).ne' hD.ne',Real.log_exp]
  rw [pinnedIncrementEquiv_val]
  funext i
  simp only [logMassIncrements,Function.comp_apply,hLog]
  ring

theorem measurePreserving_ringFreeIncrements_pinned (l : ℕ) :
    MeasurePreserving (ringFreeIncrements ∘ pinnedIncrementEquiv l) volume volume := by
  refine ⟨continuous_ringFreeIncrements.measurable.comp (pinnedIncrementEquiv l).continuous.measurable,?_⟩
  rw [← Measure.map_map continuous_ringFreeIncrements.measurable
    (pinnedIncrementEquiv l).continuous.measurable]
  exact map_pinnedIncrementMeasure_ringFreeIncrements l

theorem crossoverRankOneFreeArray_ringFreeIncrements (b : RingIncrements (l+1)) :
    crossoverRankOneFreeArray (ringFreeIncrements b)=b.val := by
  have hSum : (∑ i, b.val i)=0 := b.property
  rw [Fin.sum_univ_castSucc] at hSum
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · unfold crossoverRankOneFreeArray ringFreeIncrements
    rw [Fin.snoc_last]
    exact neg_eq_iff_add_eq_zero.mpr hSum
  · simp [crossoverRankOneFreeArray,ringFreeIncrements]

theorem integrable_crossoverPinnedRankOnePrincipalTest
    (hL : 3≤l+1) (m : ℤ) (k : ℕ) (a : ℂ) {g : P → ℂ} (hg : Measurable g)
    {M ε : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M)
    (hTop : ∀ D : Finset J, (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z)≠⊤) :
    Integrable ((crossoverPinnedRankOnePrincipalChart (l:=l) m).indicator
      (crossoverPinnedRankOneSignedTest m k a g)) volume := by
  let F := crossoverPinnedRankOneSignedTest (l:=l) m k a g
  let U := crossoverPinnedRankOnePrincipalChart (l:=l) m
  let A := (Finset.univ : Finset J).powerset
  let d := crossoverPinnedRankOneDefectIndices (l:=l) m ε
  have hU := measurableSet_crossoverPinnedRankOnePrincipalChart (l:=l) m
  have hB (D : Finset J) : Integrable ((U∩{z | d z=D}).indicator F) volume := by
    refine (integrable_norm_integral_crossoverPinnedRankOneDefectTest_le hL m k a hg hM hBd D
      (hU.inter (measurableSet_crossoverPinnedRankOneDefectIndices_eq m ε D)) ?_ (hTop D)).1
    intro z hz
    have h := mem_crossoverPinnedRankOneDefectSet_of_indices m ε hz.1
    change z∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε (d z) at h
    have hD : d z=D := hz.2
    rwa [hD] at h
  have hFS : U.indicator F = fun z ↦ ∑ D ∈ A, (U∩{z | d z=D}).indicator F z :=
    crossoverPinnedRankOneIndicator_eq_defectSum m ε A U
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) F
  rw [hFS]
  simpa only [Finset.sum_apply] using integrable_finsetSum A (fun D _ ↦ hB D)

theorem crossoverRankOneFreeCoordinates_pair (m : ℤ) (p : V × V) :
    crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) (fun i ↦ (p.1 i,p.2 i)) =
      fun i ↦ (crossoverRankOneFreeArray p.1 i,crossoverRankOneRealWindingArray m p.2 i) := by
  have h := crossoverPinnedScalarPair_free_of_sums
    (crossoverRankOneFreeArray p.1) (crossoverRankOneRealWindingArray m p.2) _
    (sum_crossoverRankOneFreeArray p.1) (sum_crossoverRankOneRealWindingArray m p.2)
  simpa only [crossoverRankOneFreeArray,crossoverRankOneRealWindingArray,Fin.snoc_castSucc] using h

def crossoverRankOneFreeWindingTest (m : ℤ) (k : ℕ) (a : ℂ) (g : P → ℂ) (x : V) : ℂ :=
    ((Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) (crossoverRankOneFreeArray x)):ℂ)*
      ∫ y in crossoverRankOneOpenWindingChart m,
        crossoverRankOneSignedRadialIntegral k a (crossoverRankOneFreeArray x)
          (crossoverRankOneRealWindingArray m y)) *
      g (unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x))

set_option maxHeartbeats 2000000 in
theorem integrable_integral_crossoverRankOnePrincipalTest_freeWinding
    (hL : 3≤l+1) (m : ℤ) (k : ℕ) (a : ℂ) {g : P → ℂ} (hg : Measurable g)
    {M ε : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M)
    (hTop : ∀ D : Finset J, (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z)≠⊤) :
    Integrable (crossoverRankOneFreeWindingTest (l:=l) m k a g) volume ∧
      (∫ z : Z, (crossoverPinnedRankOnePrincipalChart m).indicator
        (crossoverPinnedRankOneSignedTest m k a g) z)=∫ x : V, crossoverRankOneFreeWindingTest m k a g x := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
  let F := (crossoverPinnedRankOnePrincipalChart (l:=l) m).indicator
    (crossoverPinnedRankOneSignedTest m k a g)
  have hF : Integrable F volume := integrable_crossoverPinnedRankOnePrincipalTest hL m k a hg hM hBd hTop
  have hI : Integrable (F ∘ e.symm) (volume : Measure (V × V)) :=
    (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF
  have hInner (x : V) : (∫ y : V, F (e.symm (x,y)))=crossoverRankOneFreeWindingTest m k a g x := by
    unfold crossoverRankOneFreeWindingTest
    let B := crossoverRankOneFreeArray x
    let E : ℂ := Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) B)
    let G := g (unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x))
    let H (y : V) := crossoverRankOneSignedRadialIntegral k a B (crossoverRankOneRealWindingArray m y)
    change (∫ y : V, F (e.symm (x,y))) = (E*∫ y in crossoverRankOneOpenWindingChart m,H y)*G
    rw [← integral_const_mul,← integral_mul_const,← integral_indicator
      (measurableSet_crossoverRankOneOpenWindingChart m)]
    apply integral_congr_ae
    filter_upwards [ae_crossoverRankOneOpenWindingChart_iff (by omega : 0<l) m] with y hy
    have hPair := crossoverRankOneFreeCoordinates_pair m (x,y)
    change crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) (e.symm (x,y))= _ at hPair
    have hb : crossoverPinnedRankOnePositive m (e.symm (x,y))=B := by
      unfold crossoverPinnedRankOnePositive
      rw [hPair]
      rfl
    have hY : crossoverPinnedRankOneAngle m (e.symm (x,y))=crossoverRankOneRealWindingArray m y := by
      unfold crossoverPinnedRankOneAngle
      rw [hPair]
      rfl
    have hP : g (crossoverPinnedRankOneProfile m (e.symm (x,y)))=G := by
      unfold crossoverPinnedRankOneProfile G crossoverRankOneFreeLogPath
      congr 3
      exact Subtype.ext hb
    have hMem : e.symm (x,y)∈crossoverPinnedRankOnePrincipalChart m ↔
        y∈crossoverRankOneOpenWindingChart m := by
      unfold crossoverPinnedRankOnePrincipalChart
      rw [mem_ofPred_eq,hY]
      exact hy.symm
    by_cases h : y∈crossoverRankOneOpenWindingChart m
    · simp only [F,indicator_of_mem h,indicator_of_mem (hMem.mpr h),
        crossoverPinnedRankOneSignedTest,hb,hY,hP,E,H]
    · simp only [F,indicator_of_notMem h,indicator_of_notMem (mt hMem.mp h)]
  refine ⟨hI.integral_prod_left.congr (Eventually.of_forall hInner),?_⟩
  rw [← (he.symm e).integral_comp e.symm.measurableEmbedding F]
  change (∫ p : V × V, (F ∘ e.symm) p ∂(volume : Measure V).prod volume)=_
  rw [integral_prod _ hI]
  exact integral_congr_ae (Eventually.of_forall hInner)

end NHBandPoisson
