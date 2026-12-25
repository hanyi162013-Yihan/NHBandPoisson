module

public import NHBandPoisson.BoundedBorelStateViewsCoupling
public import NHBandPoisson.ProportionalPartitionMatrixViews
public import NHBandPoisson.ProportionalPoissonWindowStates
public import NHBandPoisson.ProportionalPoissonAllocation
public import NHBandPoisson.PlanarVagueMeasurableRestriction
public import NHBandPoisson.FinitePlanarPoissonRestriction

/-! The spectra restricted to a bounded Borel window can be coupled to
their finite Poisson limits with almost-sure convergence of positions
and eventual exact equality of counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure
open FinitePlanarPoisson (State configuration windowState restrictState)

def restrictSpectralViews {C : Type*} (U : Set ℂ) (v : C → PlanarVagueMeasure) (c : C) :
    PlanarVagueMeasure :=
  (v c).restrict U

theorem measurable_restrictSpectralViews {C : Type*} {U : Set ℂ} (hU : MeasurableSet U) :
    Measurable (restrictSpectralViews (C:=C) U) :=
  Measurable.of_eval fun c ↦ (PlanarVagueMeasure.measurable_restrict hU).comp (measurable_pi_apply c)

theorem FinitePlanarPoisson.planarVagueWindowCount_eq_count_of_restriction
    (v : State) (q : PlanarVagueMeasure) {U : Set ℂ}
    (hEq : (configuration v).measure=q.measure.restrict U) :
    planarVagueWindowCount U q=v.1 := by
  have hMass : (configuration v).measure univ=(v.1:ℝ≥0∞) := by
    rw [FinitePlanarPoisson.measure_configuration,Measure.finsetSum_apply]
    simp
  rw [hEq,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hMass
  change ⌊(q.measure U).toReal⌋₊=_
  rw [hMass,ENNReal.toReal_natCast,Nat.floor_natCast]

universe u

def BulkProportionalPartitionBorelWindowCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (U : Set ℂ),MeasurableSet U → Bornology.IsBounded U →
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            ∃ Q : Measure (((I → PlanarPoissonSample.State) × ℝ) × (∀ n,BandMatrix (W n) (L n))),
              Q.map (fun a ↦ a.1.1)=Measure.pi (fun _ : I ↦ PlanarPoissonSample.law) ∧
                (∀ n,Q.map (fun a ↦ a.2 n)=matrixLaw (W n) (L n)) ∧
                ∀ᵐ a ∂Q,
                  Tendsto (fun n ↦ restrictSpectralViews U
                    (ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) (a.2 n))) atTop
                    (𝓝 (restrictSpectralViews U (proportionalPartitionPoissonSample p a.1.1))) ∧
                  ∀ᶠ n in atTop,∀ c,
                    planarVagueWindowCount U (ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) (a.2 n) c)=
                      planarVagueWindowCount U (proportionalPartitionPoissonSample p a.1.1 c)

set_option maxHeartbeats 2400000 in
theorem bulkProportionalPartitionBorelWindowCoupling_of_counts_and_densityLower
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u})
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkProportionalPartitionBorelWindowCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hP z hz U hU hUb s
  obtain ⟨R,_,hR⟩ := hUb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hUk : U⊆ball (0:ℂ) (k:ℝ) := hR.trans (ball_subset_ball hk.le)
  let C := Option (Option I)
  let Ω n := BandMatrix (W n) (L n)
  let μ n := matrixLaw (W n) (L n)
  let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let X (n : ℕ) (A : Ω n) := ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) A
  let Z := proportionalPartitionPoissonSample p
  let x (n : ℕ) (A : Ω n) (c : C) := windowState U (ringOpenPartitionViewEigenvalues (P n) (e n) (s n) (z n) A c)
  let y (v : I → PlanarPoissonSample.State) (c : C) := restrictState U (proportionalPartitionPoissonWindowStates p k v c)
  have hx n c : Measurable (fun A ↦ x n A c) :=
    (FinitePlanarPoisson.measurable_windowState hU).comp (measurable_ringOpenPartitionViewEigenvalues _ _ _ _ _)
  have hy c : Measurable (fun v ↦ y v c) :=
    (FinitePlanarPoisson.measurable_restrictState hU).comp (measurable_proportionalPartitionPoissonWindowStates p k c)
  have hX n A c : (configuration (x n A c)).measure=(X n A c).measure.restrict U := by
    unfold x X
    rw [FinitePlanarPoisson.measure_configuration_windowState_eq_restrict U hU,ofFinite_ringOpenPartitionViewEigenvalues]
  have hZ v c : (configuration (y v c)).measure=(Z v c).measure.restrict U := by
    unfold y Z
    rw [FinitePlanarPoisson.measure_configuration_restrictState hU,
      measure_configuration_proportionalPartitionPoissonWindowStates,
      Measure.restrict_restrict hU,inter_eq_left.mpr hUk]
  obtain ⟨a,ha,hLower⟩ := hLower δ hδ hδ'
  have hW₀ n : 0<W n := hW n
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (ha.trans_le (hLower _ (hW n) _ (hz n))))
  obtain ⟨Q,hQ,hMarg,hLimit⟩ := exists_fullSequenceBoundedBorelStateViewsCoupling μ ν X Z hU hUb
    x y hx hy hX hZ
    (fun n c _ hB hZero ↦ ae_ringOpenPartitionConfiguration_measure_zero_of_null (P n) (e n)
      (hW₀ n) (hL₀ n) (hLeaf n) (hs n) (z n) c hB hZero)
    (fun c _ hB hZero ↦ ae_proportionalPartitionPoissonSample_measure_null p c hB hZero)
    (fun m B hB hBb ε hε ↦ by
      change ∀ᶠ n in atTop,∀ S,
        |((μ n).map (familyWindowCountVector B ∘ X n)).real S -
          (ν.map (familyWindowCountVector B ∘ Z)).real S|≤ε
      have hSource (n : ℕ) : (μ n).map (familyWindowCountVector B ∘ X n)=
          (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
            Measure (Option (Option I) → PlanarVagueMeasure)).map (familyWindowCountVector B) :=
        map_ringOpenPartitionConfiguration_windowCountVector (P n) (e n) (s n) (z n) hB
      have hTarget : ν.map (familyWindowCountVector B ∘ Z)=
          (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I) → PlanarVagueMeasure)).map
            (familyWindowCountVector B) := map_proportionalPartitionPoissonSample_windowCountVector p hB
      simp_rw [hSource,hTarget]
      have hUniform := hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hP z hz m B hB hBb
      filter_upwards [Metric.tendstoUniformly_iff.mp hUniform ε hε] with n hn S
      have h := hn S
      rw [dist_comm,Real.dist_eq] at h
      exact h.le)
  refine ⟨Q,hQ,hMarg,?_⟩
  have hXR n A : (fun c ↦ configuration (x n A c))=restrictSpectralViews U (X n A) :=
    funext fun c ↦ PlanarVagueMeasure.ext_measure (hX n A c)
  have hZR v : (fun c ↦ configuration (y v c))=restrictSpectralViews U (Z v) :=
    funext fun c ↦ PlanarVagueMeasure.ext_measure (hZ v c)
  filter_upwards [hLimit] with a h
  refine ⟨?_,?_⟩
  · change Tendsto (fun n ↦ restrictSpectralViews U (X n (a.2 n))) atTop
      (𝓝 (restrictSpectralViews U (Z a.1.1)))
    have hT := h.1.congr' (Eventually.of_forall fun n ↦ hXR n (a.2 n))
    rw [hZR] at hT
    exact hT
  · filter_upwards [h.2] with n hn c
    rw [FinitePlanarPoisson.planarVagueWindowCount_eq_count_of_restriction _ _ (hX n (a.2 n) c),
      FinitePlanarPoisson.planarVagueWindowCount_eq_count_of_restriction _ _ (hZ a.1.1 c)]
    exact hn c

end NHBandPoisson
