module

public import NHBandPoisson.PlanarPoissonBorelWindowMean
public import NHBandPoisson.PoissonWindowCountVariation
public import Mathlib.MeasureTheory.Function.Floor

/-! Changing observation windows only changes the count event when a
point lands in a region on which the two families of windows differ. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff Topology BigOperators

namespace NHBandPoisson

private theorem abs_map_measureReal_sub_le_lintegral {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω→X} (hf : Measurable f) (hg : Measurable g)
    {S : Set X} (hS : MeasurableSet S) (N : Ω→ℝ≥0∞)
    (hN : (∫⁻ x,N x ∂μ)≠∞) (hAgree : ∀ x,f x≠g x → 1≤N x) :
    |(μ.map f).real S-(μ.map g).real S|≤(∫⁻ x,N x ∂μ).toReal := by
  let D := (f ⁻¹' S)∆(g ⁻¹' S)
  have hD : MeasurableSet D := (hf hS).symmDiff (hg hS)
  rw [measureReal_def,measureReal_def,Measure.map_apply hf hS,Measure.map_apply hg hS]
  refine (abs_measureReal_sub_le_measureReal_symmDiff (hf hS).nullMeasurableSet (hg hS).nullMeasurableSet).trans ?_
  apply ENNReal.toReal_mono hN
  rw [← lintegral_indicator_one hD]
  apply lintegral_mono
  intro x
  by_cases hx : x∈D
  · rw [Set.indicator_of_mem hx,Pi.one_apply]
    apply hAgree x
    intro h
    simp [D,Set.mem_symmDiff,h] at hx
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

private theorem apply_eq_of_symmDiff_subset_of_null (m : Measure ℂ)
    {B D U : Set ℂ} (hSub : B∆D⊆U) (hU : m U=0) : m B=m D :=
  measure_congr (measure_symmDiff_eq_zero_iff.mp (measure_mono_null hSub hU))

variable {I : Type*} [Fintype I]

theorem integral_scaledBandWindowCount_eq_lintegral_toReal {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {U : Set ℂ} (hU : MeasurableSet U) :
    let N (A : BandMatrix W L) := (scaledBandWindowCount s z U A:ℝ≥0∞)
    (∫⁻ A,N A ∂μ)≠∞ ∧
      (∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ)=(∫⁻ A,N A ∂μ).toReal := by
  classical
  intro N
  let f (A : BandMatrix W L) := (scaledBandWindowCount s z U A:ℝ)
  have hM : Measurable f := Measurable.of_discrete.comp (measurable_scaledBandWindowCount s z hU)
  have hBound (A : BandMatrix W L) : ‖f A‖≤Fintype.card (Site W L) := by
    change ‖(scaledBandWindowCount s z U A:ℝ)‖≤_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [scaledBandWindowCount,finitePointWindowCount]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hI : Integrable f μ := Integrable.of_bound hM.aestronglyMeasurable _
    (Eventually.of_forall hBound)
  have he := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun A ↦ Nat.cast_nonneg
    (scaledBandWindowCount s z U A))
  simp only [f,ENNReal.ofReal_natCast] at he
  change ENNReal.ofReal (∫ A,f A ∂μ)=∫⁻ A,N A ∂μ at he
  refine ⟨he ▸ ENNReal.ofReal_ne_top,?_⟩
  rw [← he,ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

theorem abs_scaledBandWindowCountVectorLaw_sub_le_mean {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B D : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hD : ∀ i,MeasurableSet (D i))
    {U : Set ℂ} (hU : MeasurableSet U) (hSub : ∀ i,B i∆D i⊆U) (S : Set (I→ℕ)) :
    |(scaledBandWindowCountVectorLaw μ s z B).real S-(scaledBandWindowCountVectorLaw μ s z D).real S|≤
      ∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ := by
  have ⟨hFin,hMean⟩ := integral_scaledBandWindowCount_eq_lintegral_toReal μ s z hU
  rw [hMean]
  apply abs_map_measureReal_sub_le_lintegral μ (measurable_scaledBandWindowCountVector s z hB)
    (measurable_scaledBandWindowCountVector s z hD) (S.to_countable.measurableSet) _ hFin
  intro A hA
  have hPos : 0<scaledBandWindowCount s z U A := by
    apply Nat.pos_of_ne_zero
    intro hZ
    apply hA
    funext i
    let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
    let m := (PlanarVagueMeasure.ofFinite x).measure
    have h₀ : m U=0 := by
      rw [show m U=(scaledBandWindowCount s z U A:ℝ≥0∞) from measure_ofFinite_eq_windowCount x hU,
        hZ,Nat.cast_zero]
    have he := apply_eq_of_symmDiff_subset_of_null m (hSub i) h₀
    change (PlanarVagueMeasure.ofFinite x).measure (B i)=
      (PlanarVagueMeasure.ofFinite x).measure (D i) at he
    rw [measure_ofFinite_eq_windowCount x (hB i),measure_ofFinite_eq_windowCount x (hD i)] at he
    exact_mod_cast he
  exact_mod_cast Nat.succ_le_iff.mpr hPos

namespace PlanarPoissonSample

/-- Joint law of the Poisson counts, allowing overlapping Borel windows. -/
noncomputable def borelWindowCountVectorLaw (B : I→Set ℂ) : Measure (I→ℕ) :=
  law.map (fun x i ↦ ⌊(atoms x (B i)).toReal⌋₊)

omit [Fintype I] in
theorem measurable_borelWindowCountVector {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    Measurable (fun x : State ↦ fun i ↦ ⌊(atoms x (B i)).toReal⌋₊) :=
  measurable_pi_iff.mpr (fun i ↦ (measurable_atoms_apply (hB i)).ennreal_toReal.nat_floor)

omit [Fintype I] in
theorem isProbabilityMeasure_borelWindowCountVectorLaw {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) : IsProbabilityMeasure (borelWindowCountVectorLaw B) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_borelWindowCountVector hB).aemeasurable).mpr inferInstance

theorem borelWindowCountVectorLaw_singleton_of_isCompact {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (k : I→ℕ) :
    borelWindowCountVectorLaw B {k}=
      (unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k) := by
  unfold borelWindowCountVectorLaw
  change _= (law.map configuration) (planarWindowCountEvent B k)
  rw [Measure.map_apply (measurable_borelWindowCountVector fun i ↦ (hB i).measurableSet)
    (measurableSet_singleton _),
    Measure.map_apply continuous_configuration.measurable (measurableSet_planarWindowCountEvent hB k)]
  congr 1
  ext x
  have hCount (i : I) : (configuration x).measure.real (B i)=(⌊(atoms x (B i)).toReal⌋₊:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x (hB i).measurableSet (hB i).isBounded
    change (atoms x (B i)).toReal=_
    rw [hn,ENNReal.toReal_natCast,Nat.floor_natCast]
  change (fun i ↦ ⌊(atoms x (B i)).toReal⌋₊)∈({k}:Set (I→ℕ)) ↔
    configuration x∈planarWindowCountEvent B k
  rw [mem_planarWindowCountEvent_iff hCount]
  exact mem_singleton_iff.trans funext_iff

theorem abs_borelWindowCountVectorLaw_sub_le_area {B D : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hD : ∀ i,MeasurableSet (D i))
    {U : Set ℂ} (hU : MeasurableSet U) (hBound : Bornology.IsBounded U)
    (hSub : ∀ i,B i∆D i⊆U) (S : Set (I→ℕ)) :
    |(borelWindowCountVectorLaw B).real S-(borelWindowCountVectorLaw D).real S|≤volume.real U := by
  have hF : (volume : Measure ℂ) U≠∞ :=
    ne_top_of_le_ne_top hBound.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  change _≤(volume U).toReal
  rw [← lintegral_atoms_apply hU]
  have hFin : (∫⁻ x : State,atoms x U ∂law)≠∞ := by rwa [lintegral_atoms_apply hU]
  apply abs_map_measureReal_sub_le_lintegral law (measurable_borelWindowCountVector hB)
    (measurable_borelWindowCountVector hD) (S.to_countable.measurableSet) _ hFin
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x hU hBound
  have hPos : 0<n := by
    apply Nat.pos_of_ne_zero
    intro hZ
    apply hx
    funext i
    have h₀ : atoms x U=0 := by simp only [hn,hZ,Nat.cast_zero]
    rw [apply_eq_of_symmDiff_subset_of_null _ (hSub i) h₀]
  rw [hn]
  exact_mod_cast Nat.succ_le_iff.mpr hPos

end PlanarPoissonSample

end NHBandPoisson
