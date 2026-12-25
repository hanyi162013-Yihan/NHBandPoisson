module

public import NHBandPoisson.PhysicalLeafWholeSpectrumLaw

/-! Whole-plane marked configurations have the expected bounded-window
count readout and inherit the periodic spectrum's null-set property. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal Matrix ComplexConjugate Classical

namespace NHBandPoisson

theorem measure_markedPlanarConfiguration_le_ofFinite {J : Type*} [Fintype J]
    (x : J→ℂ) (keep : J→Prop) :
    (markedPlanarConfiguration x keep).measure≤(PlanarVagueMeasure.ofFinite x).measure := by
  change (∑ j : ↥(selectedMarkIndices keep),Measure.dirac (x j.val))≤∑ j,Measure.dirac (x j)
  rw [Finset.sum_coe_sort (selectedMarkIndices keep) (fun j : J ↦ Measure.dirac (x j))]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro j _ _ D
  simp

theorem measureReal_markedPlanarConfiguration_apply {J : Type*} [Fintype J]
    (x : J→ℂ) (keep : J→Prop) {B : Set ℂ} (hB : MeasurableSet B) :
    (markedPlanarConfiguration x keep).measure.real B=
      ∑ j,B.indicator (1:ℂ→ℝ) (x j)*(if keep j then 1 else 0) := by
  change ((∑ j : ↥(selectedMarkIndices keep),Measure.dirac (x j.val)) B).toReal=_
  rw [Measure.finsetSum_apply,Finset.sum_coe_sort (selectedMarkIndices keep) (fun j : J ↦ Measure.dirac (x j) B)]
  rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top (Measure.dirac (x j)) B)]
  unfold selectedMarkIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.dirac_apply' _ hB]
  by_cases hk : keep j <;> by_cases hin : x j∈B <;> simp [hk,hin,indicator]

theorem measure_ofFinite_unfoldedAdjoint_conjugate_eq {W L : ℕ}
    (A : BandMatrix W L) (s : ℝ) (z : ℂ) :
    (PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z))).measure=
      (PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))).measure := by
  change (∑ j,Measure.dirac ((s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)))=
    ∑ j,Measure.dirac ((s:ℂ)*(orderedEigenvalues A j-z))
  rw [sum_orderedEigenvalues_adjoint A (fun w ↦ Measure.dirac ((s:ℂ)*(conj w-z)))]
  simp only [starRingEnd_apply,star_star]

variable {W L : ℕ} {I J : Type*} [Fintype I]

theorem ae_physicalLeafWholeSpectrumObservation_measure_zero_of_null
    (P : OpenPathPartition L) (e : I≃P.Leaf) (hW : 0<W) (hL : 0<L)
    (hLeaf : P.minimumLength 4) {s : ℝ} (hs : 0<s) (z : ℂ) (ε : ℝ)
    (c : PhysicalLeafView I) {B : Set ℂ} (hB : MeasurableSet B) (hZero : volume B=0) :
    ∀ᵐ A ∂matrixLaw W L,(physicalLeafWholeSpectrumObservation P e s z ε A c).measure B=0 := by
  rcases c with c | ⟨_ | _,i⟩
  · exact ae_ringOpenPartitionConfiguration_measure_zero_of_null P e hW hL hLeaf hs z c hB hZero
  · filter_upwards [ae_ringOpenPartitionConfiguration_measure_zero_of_null P e hW hL hLeaf hs z
      (some none) hB hZero] with A hA
    have h := measure_markedPlanarConfiguration_le_ofFinite
      (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) (fun j ↦ 1-ε≤orderedRightLineLeafMass P (e i) j A)
    apply bot_unique
    exact (h B).trans hA.le
  · filter_upwards [ae_ringOpenPartitionConfiguration_measure_zero_of_null P e hW hL hLeaf hs z
      (some none) hB hZero] with A hA
    have h := measure_markedPlanarConfiguration_le_ofFinite
      (fun j ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)) (fun j ↦ 1-ε≤orderedRightLineLeafMass P (e i) j Aᴴ)
    rw [measure_ofFinite_unfoldedAdjoint_conjugate_eq] at h
    apply bot_unique
    exact (h B).trans hA.le

def taggedPhysicalLeafCounts (q : PhysicalLeafCountObservation I J) : PhysicalLeafView I→J→ℕ
  | .inl c => q.1 c
  | .inr (false,i) => q.2.1 i
  | .inr (true,i) => q.2.2 i

omit [Fintype I] in
theorem taggedPhysicalLeafCounts_appendLeafCountCopies (q : Option (Option I)→J→ℕ) :
    taggedPhysicalLeafCounts (appendLeafCountCopies q)=appendLeafCopies q := by
  funext c
  rcases c with c | ⟨_ | _,i⟩ <;> rfl

omit [Fintype I] in
theorem familyWindowCountVector_physicalLeafWholeSpectrumObservation
    (P : OpenPathPartition L) (e : I≃P.Leaf) (s : ℝ) (z : ℂ) (ε : ℝ)
    (B : J→Set ℂ) (hB : ∀ j,MeasurableSet (B j)) (A : BandMatrix W L) :
    familyWindowCountVector B (physicalLeafWholeSpectrumObservation P e s z ε A)=
      taggedPhysicalLeafCounts (physicalLeafCountObservation P e s z B ε A) := by
  funext c j
  rcases c with c | ⟨_ | _,i⟩
  · rfl
  · let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B j
    let x k := (s:ℂ)*(orderedEigenvalues A k-z)
    let keep k := 1-ε≤orderedRightLineLeafMass P (e i) k A
    change ⌊(markedPlanarConfiguration x keep).measure.real (B j)⌋₊=
      ⌊periodicRightLeafWindowCount P (e i) U ε A⌋₊
    rw [measureReal_markedPlanarConfiguration_apply x keep (hB j)]
    apply congrArg Nat.floor
    unfold periodicRightLeafWindowCount
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x k∈B j
    · rw [indicator_of_mem hk,indicator_of_mem (show orderedEigenvalues A k∈U from hk)]
      rfl
    · rw [indicator_of_notMem hk,indicator_of_notMem (show orderedEigenvalues A k∉U from hk)]
  · let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B j
    let x k := (s:ℂ)*(conj (orderedEigenvalues Aᴴ k)-z)
    let keep k := 1-ε≤orderedRightLineLeafMass P (e i) k Aᴴ
    change ⌊(markedPlanarConfiguration x keep).measure.real (B j)⌋₊=
      ⌊periodicLeftLeafWindowCount P (e i) U ε A⌋₊
    rw [measureReal_markedPlanarConfiguration_apply x keep (hB j)]
    apply congrArg Nat.floor
    unfold periodicLeftLeafWindowCount periodicRightLeafWindowCount
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x k∈B j
    · rw [indicator_of_mem hk,indicator_of_mem (show orderedEigenvalues Aᴴ k∈Complex.conjCLE ⁻¹' U from hk)]
      rfl
    · rw [indicator_of_notMem hk,indicator_of_notMem (show orderedEigenvalues Aᴴ k∉Complex.conjCLE ⁻¹' U from hk)]


universe u

set_option maxHeartbeats 1700000 in
theorem tendstoUniformly_physicalLeafWholeSpectrumWindowCounts
    (hCounts : BulkPeriodicPhysicalLeafBorelCountLimit.{u})
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf)
    (hLeaf : ∀ n,(P n).minimumLength 4) (p : I→Ioi (0:ℝ))
    (hp : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) (m : ℕ) (B : Fin m→Set ℂ)
    (hB : ∀ j,MeasurableSet (B j)) (hBb : ∀ j,Bornology.IsBounded (B j)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    let ε n := poissonLocalizationTolerance (W n) (W n*L n)
    let ν := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
    let X n := physicalLeafWholeSpectrumObservation (W:=W n) (P n) (e n) (s n) (z n) (ε n)
    let Z := appendLeafCopies ∘ proportionalPartitionPoissonSample p
    TendstoUniformly (fun n S ↦ ((matrixLaw (W n) (L n)).map
      (fun A c ↦ PlanarVagueMeasure.borelWindowCountVector B (X n A c))).real S)
      (fun S ↦ (ν.map (fun y c ↦ PlanarVagueMeasure.borelWindowCountVector B (Z y c))).real S) atTop := by
  intro s ε ν X Z
  let C := PhysicalLeafView I
  let J := Fin m
  let μ n := matrixLaw (W n) (L n)
  let Z₀ := proportionalPartitionPoissonSample p
  have hZ₀ : Measurable Z₀ := measurable_proportionalPartitionPoissonSample p
  let d : PhysicalLeafCountObservation I J→C→J→ℕ := taggedPhysicalLeafCounts
  have hd : Measurable d := Measurable.of_discrete
  have hDup : Measurable (appendLeafCountCopies (I:=I) (J:=J)) := Measurable.of_discrete
  let G n := physicalLeafCountObservation (W:=W n) (P n) (e n) (s n) (z n) B (ε n)
  let E := familyWindowCountVector B ∘ Z₀
  let T := ((proportionalRingOpenPartitionPoissonLaw p :
    Measure (Option (Option I)→PlanarVagueMeasure)).map (familyWindowCountVector B)).map appendLeafCountCopies
  have hG n : Measurable (G n) := measurable_physicalLeafCountObservation (P n) (e n) (s n) (z n) B hB (ε n)
  have hE : Measurable E := (measurable_familyWindowCountVector B hB).comp hZ₀
  have hActual n :
      (μ n).map (fun A c ↦ PlanarVagueMeasure.borelWindowCountVector B (X n A c))=((μ n).map (G n)).map d := by
    rw [Measure.map_map hd (hG n)]
    apply congrArg (Measure.map · (μ n))
    funext A
    exact familyWindowCountVector_physicalLeafWholeSpectrumObservation (P n) (e n) (s n) (z n) (ε n)
      B hB A
  have hLimit : ν.map (fun y c ↦ PlanarVagueMeasure.borelWindowCountVector B (Z y c))=T.map d := by
    have he : (fun y c ↦ PlanarVagueMeasure.borelWindowCountVector B (Z y c))=d∘(appendLeafCountCopies∘E) := by
      funext y c
      rcases c with c | ⟨_ | _,i⟩ <;> rfl
    rw [he,← Measure.map_map hd (hDup.comp hE),← Measure.map_map hDup hE]
    have h := map_proportionalPartitionPoissonSample_windowCountVector p hB
    change ν.map E=_ at h
    rw [h]

  have hTV := hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz m B hB hBb
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  filter_upwards [Metric.tendstoUniformly_iff.mp hTV η hη] with n hn S
  have hSm : MeasurableSet S := MeasurableSet.of_discrete
  rw [hActual,hLimit,Real.dist_eq,abs_sub_comm,measureReal_def,measureReal_def,
    Measure.map_apply hd hSm,Measure.map_apply hd hSm,← measureReal_def,← measureReal_def]
  have h := hn (d ⁻¹' S)
  rw [Real.dist_eq,abs_sub_comm] at h
  exact h

end NHBandPoisson
