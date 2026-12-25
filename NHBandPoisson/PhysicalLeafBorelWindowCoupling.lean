module

public import NHBandPoisson.PhysicalLeafWholeSpectrumAlmostSure
public import NHBandPoisson.PhysicalLeafWindowCountIndicator

/-! In an arbitrary fixed bounded Borel window, all marked spectra
can be coupled with almost-sure limits and eventual exact counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

universe u

def BulkPeriodicPhysicalLeafBorelWindowCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ a : ℂ,a∉B →
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            let ε n := poissonLocalizationTolerance (W n) (W n*L n)
            ∃ Q : Measure (((I→PlanarPoissonSample.State)×ℝ)×(∀ n,BandMatrix (W n) (L n))),
              Q.map (fun q ↦ appendLeafCopies (proportionalPartitionPoissonSample p q.1.1))=
                ((proportionalRingOpenPartitionPoissonLaw p).map appendLeafCopies:
                  Measure (PhysicalLeafView I→PlanarVagueMeasure)) ∧
              (∀ n,Q.map (fun q ↦ q.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ q ∂Q,
                let limit := restrictSpectralViews B (appendLeafCopies (proportionalPartitionPoissonSample p q.1.1))
                let obs n := physicalLeafWindowObservation (P n) (e n) (s n) (z n) a B (ε n) (q.2 n)
                Tendsto obs atTop (𝓝 limit) ∧
                  ∀ᶠ n in atTop,∀ c,planarVagueWindowCount B (obs n c)=planarVagueWindowCount B (limit c)

set_option maxHeartbeats 2000000 in
theorem bulkPeriodicPhysicalLeafBorelWindowCoupling_of_countLimit_and_densityLower
    (hCounts : BulkPeriodicPhysicalLeafBorelCountLimit.{u})
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicPhysicalLeafBorelWindowCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz B hB hBb a ha s ε
  let C := PhysicalLeafView I
  let Ω n := BandMatrix (W n) (L n)
  let Y := I→PlanarPoissonSample.State
  let μ n := matrixLaw (W n) (L n)
  let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let X n := physicalLeafWholeSpectrumObservation (W:=W n) (P n) (e n) (s n) (z n) (ε n)
  let x n := physicalLeafWindowStates (W:=W n) (P n) (e n) (s n) (z n) a B (ε n)
  let Z₀ := proportionalPartitionPoissonSample p
  let Z := appendLeafCopies (I:=I) ∘ Z₀
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hBk : B⊆ball (0:ℂ) (k:ℝ) := hBR.trans (ball_subset_ball hk.le)
  let y (q : Y) (c : C) := restrictState B (appendLeafCopies (proportionalPartitionPoissonWindowStates p k q) c)
  have hZ₀ := measurable_proportionalPartitionPoissonSample p
  have hCopy : Measurable (appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)) := continuous_appendLeafCopies.measurable
  have hx n c : Measurable (fun A ↦ x n A c) := (measurable_pi_apply c).comp
    (measurable_physicalLeafWindowStates (P n) (e n) (s n) (z n) a hB (ε n))
  have hy (c : C) : Measurable (fun q ↦ y q c) := by
    rcases c with c | ⟨b,i⟩
    · exact (measurable_restrictState hB).comp (measurable_proportionalPartitionPoissonWindowStates p k c)
    · exact (measurable_restrictState hB).comp
        (measurable_proportionalPartitionPoissonWindowStates p k (some (some i)))
  have hSource n (A : Ω n) c : (configuration (x n A c)).measure=(X n A c).measure.restrict B := by
    have h := restrict_physicalLeafWholeSpectrumObservation_eq_windowObservation
      (P n) (e n) (s n) (z n) hB ha (ε n) A
    exact congrArg PlanarVagueMeasure.measure (congrFun h c).symm
  have hTarget (q : Y) (c : C) : (configuration (y q c)).measure=(Z q c).measure.restrict B := by
    have hy' (d : Option (Option I)) :
        (configuration (restrictState B (proportionalPartitionPoissonWindowStates p k q d))).measure=
          (Z₀ q d).measure.restrict B := by
      rw [measure_configuration_restrictState hB,measure_configuration_proportionalPartitionPoissonWindowStates,
        Measure.restrict_restrict hB,inter_eq_left.mpr hBk]
    rcases c with c | ⟨b,i⟩
    · exact hy' c
    · exact hy' (some (some i))
  have hTargetNull (c : C) (U : Set ℂ) (hU : MeasurableSet U) (hZero : volume U=0) :
      ∀ᵐ q ∂ν,(Z q c).measure U=0 := by
    rcases c with c | ⟨b,i⟩
    · exact ae_proportionalPartitionPoissonSample_measure_null p c hU hZero
    · exact ae_proportionalPartitionPoissonSample_measure_null p (some (some i)) hU hZero
  obtain ⟨d,hd,hν⟩ := hLower δ hδ hδ'
  have hW₀ n : 0<W n := hW n
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n))
    (hd.trans_le (hν _ (hW n) _ (hz n))))
  have hSourceNull n (c : C) (U : Set ℂ) (hU : MeasurableSet U) (hZero : volume U=0) :
      ∀ᵐ A ∂μ n,(X n A c).measure U=0 :=
    ae_physicalLeafWholeSpectrumObservation_measure_zero_of_null (P n) (e n) (hW₀ n) (hL₀ n)
      (hLeaf n) (hs n) (z n) (ε n) c hU hZero
  obtain ⟨Q,hQ,hMarg,hLim⟩ := exists_fullSequenceBoundedBorelStateViewsCoupling μ ν X Z hB hBb x y
    hx hy hSource hTarget hSourceNull hTargetNull (fun j D hD hDb η hη ↦ by
      have hTV := tendstoUniformly_physicalLeafWholeSpectrumWindowCounts hCounts hδ hδ'
        W L hW hL hN hScale P e hLeaf p hp z hz j D hD hDb
      filter_upwards [Metric.tendstoUniformly_iff.mp hTV η hη] with n hn S
      have h := hn S
      rw [Real.dist_eq,abs_sub_comm] at h
      exact h.le)
  refine ⟨Q,?_,hMarg,?_⟩
  · have hPr : Measurable (fun q : ((Y×ℝ)×(∀ n,Ω n)) ↦ q.1.1) := measurable_fst.comp measurable_fst
    change Q.map (Z ∘ (fun q : ((Y×ℝ)×(∀ n,Ω n)) ↦ q.1.1))=_
    rw [← Measure.map_map (hCopy.comp hZ₀) hPr,hQ]
    change ν.map (appendLeafCopies ∘ Z₀)=_
    rw [← Measure.map_map hCopy hZ₀,map_proportionalPartitionPoissonSample]
    rfl
  · have hZeq q : (fun c ↦ configuration (y q c))=restrictSpectralViews B (Z q) :=
      funext fun c ↦ PlanarVagueMeasure.ext_measure (hTarget q c)
    filter_upwards [hLim] with q h
    refine ⟨hZeq q.1.1 ▸ h.1,?_⟩
    filter_upwards [h.2] with n hn c
    have hCountX : planarVagueWindowCount B (configuration (x n (q.2 n) c))=(x n (q.2 n) c).1 :=
      windowCount_configuration_eq_state_count hB _ (fun j hj ↦
        physicalLeafWindowStates_activeMarks_mem (P n) (e n) (s n) (z n) a hB (ε n) (q.2 n) c j hj)
    have hCountY : planarVagueWindowCount B (configuration (y q.1.1 c))=(y q.1.1 c).1 :=
      windowCount_configuration_eq_state_count hB _ (fun j hj ↦ windowState_activeMarks_mem hB _ j hj)
    change planarVagueWindowCount B (configuration (x n (q.2 n) c))=
      planarVagueWindowCount B (restrictSpectralViews B (Z q.1.1) c)
    rw [← hZeq,hCountX,hCountY,hn c]

end NHBandPoisson
