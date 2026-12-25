module

public import NHBandPoisson.ProportionalPartitionMatrixViews
public import NHBandPoisson.ProportionalPoissonWindowStates
public import NHBandPoisson.FiniteViewsAlmostSureMatching

/-! A single coupling across the full sequence preserves the actual
periodic matrix, its open cut, and all the labeled subpaths at every
size. Their vague limits hold almost surely on this coupling. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology

namespace NHBandPoisson

open PlanarVagueMeasure

universe u

def BulkProportionalRingOpenPartitionAlmostSureSpectra : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          ∃ Q : Measure (((I → PlanarPoissonSample.State) × ℝ) × (∀ n,BandMatrix (W n) (L n))),
            Q.map (fun a ↦ proportionalPartitionPoissonSample p a.1.1)=
                (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I)→PlanarVagueMeasure)) ∧
              (∀ n,Q.map (fun a ↦ a.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ a ∂Q,Tendsto (fun n ↦ ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) (a.2 n)) atTop
                (𝓝 (proportionalPartitionPoissonSample p a.1.1))

set_option maxHeartbeats 2400000 in
theorem bulkProportionalRingOpenPartitionAlmostSureSpectra_of_counts_and_densityLower
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u})
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalRingOpenPartitionAlmostSureSpectra.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let C := Option (Option I)
  let J (n : ℕ) (c : C) := RingOpenPartitionViewIndex (W n) (P n) (e n) c
  let _ : ∀ n c,Fintype (J n c) := fun _ _ ↦ inferInstanceAs (Fintype (Fin _))
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (c : C) (j : J n c) :=
    ringOpenPartitionViewEigenvalues (P n) (e n) (s n) (z n) A c j
  let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let μ n := matrixLaw (W n) (L n)
  let Z := proportionalPartitionPoissonSample p
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) :=
    ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) A
  have hView n A c : ofFinite (X n A c)=Y n A c :=
    ofFinite_ringOpenPartitionViewEigenvalues _ _ _ _ _ _
  have hX n c : Measurable (fun A ↦ X n A c) :=
    measurable_ringOpenPartitionViewEigenvalues _ _ _ _ _
  obtain ⟨a,ha,hLower⟩ := hLower δ hδ hδ'
  have hW₀ n : 0<W n := hW n
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (ha.trans_le (hLower _ (hW n) _ (hz n))))
  have hNull n (c : C) B (hB : MeasurableSet B) (hZero : volume B=0) :
      ∀ᵐ A ∂μ n,finitePointWindowCount (X n A c) B=0 := by
    exact ae_ringOpenPartitionView_windowCount_zero_of_null (P n) (e n)
      (hW₀ n) (hL₀ n) (hLeaf n) (hs n) (z n) c hB hZero
  have hTarget := map_proportionalPartitionPoissonSample p
  have hZ : Measurable Z := measurable_proportionalPartitionPoissonSample p
  obtain ⟨Q,hQ,hMarg,hConv⟩ := exists_fullSequenceFiniteSpectralViewsCoupling_of_diskGridCounts μ ν Z
    (proportionalPartitionPoissonWindowStates p) (measurable_proportionalPartitionPoissonWindowStates p)
    (measure_configuration_proportionalPartitionPoissonWindowStates p)
    (fun c _ hB hZero ↦ ae_proportionalPartitionPoissonSample_measure_null p c hB hZero) X hX hNull
    (fun k m _ ε hε ↦ by
      let B := diskGridCell k m
      have hB := measurableSet_diskGridCell k m
      have hBb (i : Fin (m*m)) : Bornology.IsBounded (B i) :=
        isBounded_ball.subset (diskGridCell_subset_ball k m i)
      have hRead (n : ℕ) : (fun A c i ↦ finitePointWindowCount (X n A c) (B i)) =
          familyWindowCountVector B ∘ Y n := by
        funext A c i
        change _ = planarVagueWindowCountVector B (Y n A c) i
        rw [← hView,planarVagueWindowCountVector_ofFinite _ B hB]
      have hSrc (n : ℕ) :
          (μ n).map (familyWindowCountVector B ∘ Y n)=
            (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
              Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B) := by
        exact map_ringOpenPartitionConfiguration_windowCountVector (P n) (e n) (s n) (z n) hB
      have hTar : ν.map (fun y c ↦ borelWindowCountVector B (Z y c)) =
          (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I)→PlanarVagueMeasure)).map
            (familyWindowCountVector B) := by
        change ν.map (familyWindowCountVector B ∘ Z)=_
        exact map_proportionalPartitionPoissonSample_windowCountVector p hB
      change ∀ᶠ n in atTop,∀ S,
        |((μ n).map (fun A c i ↦ finitePointWindowCount (X n A c) (B i))).real S-
          (ν.map (fun y c ↦ borelWindowCountVector B (Z y c))).real S|≤ε
      simp_rw [hRead,hSrc,hTar]
      have hUniform := hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hP z hz (m*m) B hB hBb
      filter_upwards [Metric.tendstoUniformly_iff.mp hUniform ε hε] with n hn S
      have h := hn S
      rw [dist_comm,Real.dist_eq] at h
      exact h.le)
  refine ⟨Q,?_,hMarg,?_⟩
  · have hProjection : Measurable (fun a : ((I → PlanarPoissonSample.State) × ℝ) ×
        (∀ n,BandMatrix (W n) (L n)) ↦ a.1.1) := measurable_fst.comp measurable_fst
    change Q.map (Z ∘ (fun a ↦ a.1.1))=_
    rw [← Measure.map_map hZ hProjection,hQ]
    exact hTarget
  · filter_upwards [hConv] with a ha
    apply tendsto_pi_nhds.mpr
    intro c
    change Tendsto (fun n ↦ Y n (a.2 n) c) atTop (𝓝 (Z a.1.1 c))
    simpa only [hView] using ha c

end NHBandPoisson
