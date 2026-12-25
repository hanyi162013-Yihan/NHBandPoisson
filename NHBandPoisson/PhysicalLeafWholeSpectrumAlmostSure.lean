module

public import NHBandPoisson.PhysicalLeafWholeSpectrumCounts
public import NHBandPoisson.SpectralStateViewsAlmostSureMatching

/-! A full-sequence coupling preserves each original matrix law and
makes all physically marked spectra converge vaguely almost surely. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

universe u

def BulkPeriodicPhysicalLeafWholeSpectrumAlmostSure : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let ε n := poissonLocalizationTolerance (W n) (W n*L n)
          ∃ Q : Measure (((I→PlanarPoissonSample.State)×ℝ)×(∀ n,BandMatrix (W n) (L n))),
            Q.map (fun a ↦ appendLeafCopies (proportionalPartitionPoissonSample p a.1.1))=
              ((proportionalRingOpenPartitionPoissonLaw p).map appendLeafCopies:
                Measure (PhysicalLeafView I→PlanarVagueMeasure)) ∧
              (∀ n,Q.map (fun a ↦ a.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ a ∂Q,Tendsto (fun n ↦ physicalLeafWholeSpectrumObservation
                (P n) (e n) (s n) (z n) (ε n) (a.2 n)) atTop
                (𝓝 (appendLeafCopies (proportionalPartitionPoissonSample p a.1.1)))

set_option maxHeartbeats 2700000 in
theorem bulkPeriodicPhysicalLeafWholeSpectrumAlmostSure_of_countLimit_and_densityLower
    (hCounts : BulkPeriodicPhysicalLeafBorelCountLimit.{u})
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicPhysicalLeafWholeSpectrumAlmostSure.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz s ε
  let C := PhysicalLeafView I
  let Ω n := BandMatrix (W n) (L n)
  let Y := I→PlanarPoissonSample.State
  let μ n := matrixLaw (W n) (L n)
  let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let X n := physicalLeafWholeSpectrumObservation (W:=W n) (P n) (e n) (s n) (z n) (ε n)
  let u n (k : ℕ) := physicalLeafWindowStates (W:=W n) (P n) (e n) (s n) (z n) (((k+1:ℕ):ℂ))
    (ball (0:ℂ) (k:ℝ)) (ε n)
  let Z₀ := proportionalPartitionPoissonSample p
  let Z := appendLeafCopies (I:=I) ∘ Z₀
  let v k (y : Y) := appendLeafCopies (proportionalPartitionPoissonWindowStates p k y)
  have hX n : Measurable (X n) := measurable_physicalLeafWholeSpectrumObservation (P n) (e n) (s n) (z n) (ε n)
  have hZ₀ : Measurable Z₀ := measurable_proportionalPartitionPoissonSample p
  have hCopy : Measurable (appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)) := continuous_appendLeafCopies.measurable
  have hZ : Measurable Z := hCopy.comp hZ₀
  have hv k (c : C) : Measurable (fun y ↦ v k y c) := by
    rcases c with c | ⟨b,i⟩
    · exact measurable_proportionalPartitionPoissonWindowStates p k c
    · exact measurable_proportionalPartitionPoissonWindowStates p k (some (some i))
  have hSource n k (A : Ω n) c : (configuration (u n k A c)).measure=(X n A c).measure.restrict (ball 0 (k:ℝ)) := by
    have ha : (((k+1:ℕ):ℂ))∉ball (0:ℂ) (k:ℝ) := by
      rw [mem_ball,dist_zero_right,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
      linarith
    have h := restrict_physicalLeafWholeSpectrumObservation_eq_windowObservation
      (P n) (e n) (s n) (z n) (measurableSet_ball (x:=(0:ℂ))) ha (ε n) A
    exact congrArg PlanarVagueMeasure.measure (congrFun h c).symm
  have hTarget k y (c : C) : (configuration (v k y c)).measure=(Z y c).measure.restrict (ball 0 (k:ℝ)) := by
    rcases c with c | ⟨b,i⟩
    · exact measure_configuration_proportionalPartitionPoissonWindowStates p k y c
    · exact measure_configuration_proportionalPartitionPoissonWindowStates p k y (some (some i))
  have hTargetNull (c : C) (B : Set ℂ) (hB : MeasurableSet B) (hZero : volume B=0) :
      ∀ᵐ y ∂ν,(Z y c).measure B=0 := by
    rcases c with c | ⟨b,i⟩
    · exact ae_proportionalPartitionPoissonSample_measure_null p c hB hZero
    · exact ae_proportionalPartitionPoissonSample_measure_null p (some (some i)) hB hZero
  obtain ⟨a,ha,hν⟩ := hLower δ hδ hδ'
  have hW₀ n : 0<W n := hW n
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos.mpr
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (ha.trans_le (hν _ (hW n) _ (hz n))))
  have hNull n (c : C) (B : Set ℂ) (hB : MeasurableSet B) (hZero : volume B=0) :
      ∀ᵐ A ∂μ n,(X n A c).measure B=0 :=
    ae_physicalLeafWholeSpectrumObservation_measure_zero_of_null (P n) (e n) (hW₀ n) (hL₀ n)
      (hLeaf n) (hs n) (z n) (ε n) c hB hZero
  obtain ⟨Q,hQ,hMarg,hVague⟩ := exists_fullSequenceSpectralStateViewsCoupling_of_diskGridCounts
    μ ν X hX u hSource hNull Z v hv hTarget hTargetNull (fun k m _ η hη ↦ by
      let B := diskGridCell k m
      have hB := measurableSet_diskGridCell k m
      have hBb (j : Fin (m*m)) : Bornology.IsBounded (B j) :=
        isBounded_ball.subset (diskGridCell_subset_ball k m j)
      have hTV := tendstoUniformly_physicalLeafWholeSpectrumWindowCounts hCounts hδ hδ' W L
        hW hL hN hScale P e hLeaf p hp z hz (m*m) B hB hBb
      filter_upwards [Metric.tendstoUniformly_iff.mp hTV η hη] with n hn S
      have h := hn S
      rw [Real.dist_eq,abs_sub_comm] at h
      exact h.le)
  refine ⟨Q,?_,hMarg,?_⟩
  · have hP : Measurable (fun a : ((Y×ℝ)×(∀ n,Ω n)) ↦ a.1.1) := measurable_fst.comp measurable_fst
    change Q.map (Z ∘ (fun a : ((Y×ℝ)×(∀ n,Ω n)) ↦ a.1.1))=_
    rw [← Measure.map_map hZ hP,hQ]
    unfold Z
    rw [← Measure.map_map hCopy hZ₀,map_proportionalPartitionPoissonSample]
    rfl
  · exact hVague.mono fun a h ↦ tendsto_pi_nhds.mpr h

end NHBandPoisson
