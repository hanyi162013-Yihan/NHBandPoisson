module

public import NHBandPoisson.PhysicalLeafWindowCounts
public import NHBandPoisson.ProportionalPartitionBorelCountLimit
public import NHBandPoisson.ProportionalPartitionMatrixViews

/-! The left and right physical eigenline counts converge jointly in
total variation with the periodic, open and cut-path spectral counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology Matrix

namespace NHBandPoisson

variable {W L : ℕ} {I J : Type*} [Fintype I]

abbrev PhysicalLeafCountObservation (I J : Type*) :=
  (Option (Option I) → J → ℕ) × (I → J → ℕ) × (I → J → ℕ)

def appendLeafCountCopies (q : Option (Option I) → J → ℕ) : PhysicalLeafCountObservation I J :=
  (q,fun i ↦ q (some (some i)),fun i ↦ q (some (some i)))

def physicalLeafCountObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) (B : J→Set ℂ) (ε : ℝ) (A : BandMatrix W L) :
    PhysicalLeafCountObservation I J :=
  let U j := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B j
  (familyWindowCountVector B (ringOpenPartitionConfiguration P e s z A),
    fun i j ↦ ⌊periodicRightLeafWindowCount P (e i) (U j) ε A⌋₊,
    fun i j ↦ ⌊periodicLeftLeafWindowCount P (e i) (U j) ε A⌋₊)

theorem measurable_physicalLeafCountObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) (B : J→Set ℂ) (hB : ∀ j,MeasurableSet (B j)) (ε : ℝ) :
    Measurable (physicalLeafCountObservation (W:=W) P e s z B ε) := by
  have hU j : MeasurableSet ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B j) :=
    ((measurable_id.sub_const z).const_mul (s:ℂ)) (hB j)
  exact ((measurable_familyWindowCountVector B hB).comp
    (measurable_ringOpenPartitionConfiguration P e s z)).prodMk
      ((Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_periodicRightLeafWindowCount P (e i) (hU j) ε).nat_floor).prodMk
      (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_periodicLeftLeafWindowCount P (e i) (hU j) ε).nat_floor))

theorem physicalLeafCountObservation_eq_appendLeafCountCopies
    (P : OpenPathPartition L) (e : I≃P.Leaf) (s : ℝ) (z : ℂ)
    (B : J→Set ℂ) (hB : ∀ j,MeasurableSet (B j)) {ε η : ℝ} (hε : ε<1/2)
    (A : BandMatrix W L) (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    (hMatch : ∀ j,HasPhysicalLeafMatching P s z (B j) ε η A) :
    physicalLeafCountObservation P e s z B ε A=
      appendLeafCountCopies (familyWindowCountVector B (ringOpenPartitionConfiguration P e s z A)) := by
  let U j := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B j
  have hRead i j : familyWindowCountVector B (ringOpenPartitionConfiguration P e s z A) (some (some i)) j=
      scaledBandWindowCount s z (B j) (P.leafMatrix (cutPeriodicWrap A) (e i)) := by
    rw [familyWindowCountVector,← ofFinite_ringOpenPartitionViewEigenvalues,
      planarVagueWindowCountVector_ofFinite _ B hB]
    rfl
  have hR i j :
      ⌊periodicRightLeafWindowCount P (e i) (U j) ε A⌋₊=
      familyWindowCountVector B (ringOpenPartitionConfiguration P e s z A) (some (some i)) j := by
    rw [periodicRightLeafWindowCount_eq_cut_count_of_physicalMatching P (e i) s z (B j) hε A hSep (hMatch j),
      Nat.floor_natCast,hRead]
  have hL i j :
      ⌊periodicLeftLeafWindowCount P (e i) (U j) ε A⌋₊=
      familyWindowCountVector B (ringOpenPartitionConfiguration P e s z A) (some (some i)) j := by
    rw [periodicLeftLeafWindowCount_eq_right_of_physicalMatching P (e i) s z (B j) hε A hSep hSep' (hMatch j)]
    exact hR i j
  exact Prod.ext rfl (Prod.ext (funext fun i ↦ funext (hR i)) (funext fun i ↦ funext (hL i)))

theorem ae_charpoly_adjoint_separable (W L : ℕ) (hW : 0<W) :
    ∀ᵐ A ∂matrixLaw W L,Aᴴ.charpoly.Separable := by
  let T : BandMatrix W L→BandMatrix W L := Matrix.conjTranspose
  have h : ∀ᵐ A ∂(matrixLaw W L).map T,A.charpoly.Separable := by
    rw [show (matrixLaw W L).map T=matrixLaw W L from matrixLaw_map_adjoint W L]
    exact ae_charpoly_separable hW
  exact (ae_map_iff (continuous_adjoint W L).measurable.aemeasurable measurableSet_charpoly_separable).mp h

universe u

def BulkPeriodicPhysicalLeafBorelCountLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ m : ℕ,∀ B : Fin m→Set ℂ,(∀ j,MeasurableSet (B j)) → (∀ j,Bornology.IsBounded (B j)) →
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            let ε n := poissonLocalizationTolerance (W n) (W n*L n)
            TendstoUniformly (fun n S ↦
              ((matrixLaw (W n) (L n)).map (physicalLeafCountObservation (P n) (e n) (s n) (z n) B (ε n))).real S)
              (fun S ↦ (((proportionalRingOpenPartitionPoissonLaw p :
                Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).map
                  appendLeafCountCopies).real S) atTop

set_option maxHeartbeats 1800000 in
theorem bulkPeriodicPhysicalLeafBorelCountLimit_of_matching_and_counts
    (hMatch : BulkPeriodicPhysicalLeafMatching.{u})
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u}) :
    BulkPeriodicPhysicalLeafBorelCountLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz m B hB hBb s ε
  let μ n := matrixLaw (W n) (L n)
  let X n := familyWindowCountVector B ∘ ringOpenPartitionConfiguration (W:=W n) (P n) (e n) (s n) (z n)
  let Q := ((proportionalRingOpenPartitionPoissonLaw p :
    Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B))
  let d : (Option (Option I)→Fin m→ℕ)→PhysicalLeafCountObservation I (Fin m) := appendLeafCountCopies
  let Y n := physicalLeafCountObservation (W:=W n) (P n) (e n) (s n) (z n) B (ε n)
  let F n (j : Fin m) := {A : BandMatrix (W n) (L n) |
    ¬HasPhysicalLeafMatching (P n) (s n) (z n) (B j) (ε n) 1 A}
  let Bad n := {A : BandMatrix (W n) (L n) | Y n A≠d (X n A)}
  have hx n : Measurable (X n) := (measurable_familyWindowCountVector B hB).comp
    (measurable_ringOpenPartitionConfiguration (P n) (e n) (s n) (z n))
  have hy n : Measurable (Y n) := measurable_physicalLeafCountObservation (P n) (e n) (s n) (z n) B hB (ε n)
  have hd : Measurable d := Measurable.of_discrete
  have hF j : Tendsto (fun n ↦ (μ n).real (F n j)) atTop (𝓝 0) :=
    hMatch δ hδ hδ' W L hW hL hN hScale I P e p hp z hz (B j) (hB j) (hBb j) 1 zero_lt_one
  have hSum : Tendsto (fun n ↦ ∑ j,(μ n).real (F n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ ↦ hF j)
  have hBad : Tendsto (fun n ↦ (μ n).real (Bad n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hSum
    apply Eventually.of_forall
    intro n
    have hN₁ : 1<W n*L n :=
      (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
    have hε : ε n<1/2 := (poissonLocalizationTolerance_pos_lt_half (hW n) hN₁).2
    have hSub : ∀ᵐ A ∂μ n,A∈Bad n → A∈⋃ j,F n j := by
      filter_upwards [ae_charpoly_separable (ℓ:=L n) (hW n),
        ae_charpoly_adjoint_separable (W n) (L n) (hW n)] with A hA hA' hBd
      by_contra hOut
      have hMatch j : HasPhysicalLeafMatching (P n) (s n) (z n) (B j) (ε n) 1 A := by
        by_contra hj
        exact hOut (mem_iUnion.mpr ⟨j,hj⟩)
      exact hBd (physicalLeafCountObservation_eq_appendLeafCountCopies (P n) (e n) (s n) (z n)
        B hB hε A hA hA' hMatch)
    exact (ENNReal.toReal_mono (measure_ne_top (μ n) _) (measure_mono_ae hSub)).trans
      (measureReal_iUnion_fintype_le _)
  have hRaw := hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz m B hB hBb
  have hProj : TendstoUniformly (fun n S ↦ ((μ n).map (X n)).real S) (fun S ↦ Q.real S) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro a ha
    filter_upwards [Metric.tendstoUniformly_iff.mp hRaw a ha] with n hn S
    have he : (μ n).map (X n)=
        ((ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n) :
          Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)) :=
      map_ringOpenPartitionConfiguration_windowCountVector (P n) (e n) (s n) (z n) hB
    rw [he]
    exact hn S
  apply Metric.tendstoUniformly_iff.mpr
  intro a ha
  filter_upwards [(tendsto_order.mp hBad).2 (a/2) (by positivity),
    Metric.tendstoUniformly_iff.mp hProj (a/2) (by positivity)] with n hn hg S
  have hSm : MeasurableSet S := MeasurableSet.of_discrete
  have hFirst : |((μ n).map (Y n)).real S-((μ n).map (d∘X n)).real S|≤(μ n).real (Bad n) := by
    exact abs_measureReal_map_sub_le_of_agree_outside (μ n) (hy n) (hd.comp (hx n)) hSm
      (fun A hA ↦ not_not.mp hA)
  have hSecond : |((μ n).map (d∘X n)).real S-(Q.map d).real S|<a/2 := by
    rw [← Measure.map_map hd (hx n),measureReal_def,measureReal_def,
      Measure.map_apply hd hSm,Measure.map_apply hd hSm]
    simpa only [Real.dist_eq,abs_sub_comm,measureReal_def] using hg (d ⁻¹' S)
  change dist ((Q.map d).real S) (((μ n).map (Y n)).real S)<a
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_sub_le _ (((μ n).map (d∘X n)).real S) _).trans_lt
    (by linarith only [hFirst,hSecond,hn])

end NHBandPoisson
