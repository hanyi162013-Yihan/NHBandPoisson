module

public import NHBandPoisson.BarycenterObservationRectangles
public import NHBandPoisson.PoissonIIDWindowMean
public import NHBandPoisson.WindowFamilyMatchingSymmDiff

/-! Changing the spectral side of a location rectangle changes its
count only if the spectrum hits the spectral symmetric difference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff Matrix ComplexConjugate Classical

namespace NHBandPoisson

open FiniteBorelObservation

private theorem mem_barycenterRectangle_congr
    {p : OrientedBarycenterPoint} {S C : Set ℂ} (h : p.2.1∉S∆C)
    (b : Bool) (T : Set ℝ) : p∈barycenterRectangle b S T ↔ p∈barycenterRectangle b C T := by
  have hW : p.2.1∈S ↔ p.2.1∈C := ⟨fun hs ↦ by by_contra hc; exact h (Or.inl ⟨hs,hc⟩),
    fun hc ↦ by by_contra hs; exact h (Or.inr ⟨hc,hs⟩)⟩
  simp only [barycenterRectangle,mem_prod,hW]

private theorem atomCount_congr_window {I : Type*} (J : Finset I) (x : I→OrientedBarycenterPoint)
    {U V : Set OrientedBarycenterPoint} (h : ∀ i∈J,x i∈U ↔ x i∈V) :
    atomCount J x U=atomCount J x V := by
  unfold atomCount
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun hi ↦ ⟨hi.1,(h i hi.1).mp hi.2⟩,fun hi ↦ ⟨hi.1,(h i hi.1).mpr hi.2⟩⟩

private theorem notMem_of_sum_hits_zero {J : Type*} [Fintype J] (x : J→ℂ) (E : Set ℂ)
    (h : (∑ j,if x j∈E then (1:ℝ) else 0)=0) (j : J) : x j∉E := by
  intro hj
  have hL := Finset.single_le_sum (f:=fun j : J ↦ if x j∈E then (1:ℝ) else 0)
    (fun i _ ↦ by split <;> norm_num) (Finset.mem_univ j)
  rw [ite_eq_left hj,h] at hL
  norm_num at hL

theorem periodicBarycenterAtoms_avoid {W L : ℕ} (s : ℝ) (z : ℂ)
    {E : Set ℂ} (A : BandMatrix W L) (h : scaledBandWindowCount s z E A=0)
    (i : Bool×Fin (Fintype.card (Site W L))) : (periodicBarycenterAtoms s z A i).2.1∉E := by
  rcases i with ⟨b,j⟩
  cases b
  · apply notMem_of_sum_hits_zero (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) E _ j
    have hm := scaledBandWindowCount_cast_eq_sum s z E A
    rw [h,Nat.cast_zero] at hm
    simpa only [indicator,Pi.one_apply] using hm.symm
  · apply notMem_of_sum_hits_zero (fun j ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)) E _ j
    rw [sum_unfoldedAdjoint_windowIndicator_eq,h,Nat.cast_zero]

theorem boundedWindowBarycenterPoissonSampleLaw_real_spectralHits_le {B : Set ℂ}
    (hBb : Bornology.IsBounded B) {E : Set ℂ} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) :
    (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))).real
      (poissonIIDHits (Prod.fst ⁻¹' E))≤volume.real E := by
  let σ := (volume : Measure ℂ).restrict B
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let π := FinitePlanarPoisson.positions σ
  let τ := uniformBlockLocationLaw
  let r := FinitePlanarPoisson.rate σ
  have hD : (Prod.fst ⁻¹' E : Set (ℂ×ℝ))=E×ˢ(univ:Set ℝ) := by
    ext p
    simp
  have he : (r:ℝ≥0∞)*(π.prod τ) (Prod.fst ⁻¹' E)=σ E := by
    rw [hD,Measure.prod_prod,measure_univ,mul_one]
    unfold r FinitePlanarPoisson.rate
    rw [ENNReal.coe_toNNReal (measure_ne_top σ _)]
    by_cases hσ : σ univ=0
    · have hσ₀ : σ=0 := Measure.measure_univ_eq_zero.mp hσ
      simp [hσ₀]
    · unfold π FinitePlanarPoisson.positions
      rw [ite_eq_right hσ,Measure.smul_apply,smul_eq_mul,← mul_assoc,
        ENNReal.mul_inv_cancel hσ (measure_ne_top σ _),one_mul]
  have hRaw := poissonIIDLaw_hits_le r (π.prod τ) (measurable_fst hE)
  rw [he] at hRaw
  refine ENNReal.toReal_mono (FinitePlanarPoisson.boundedWindow_volume_lt_top hEb).ne
    (hRaw.trans ?_)
  exact Measure.restrict_le_self E

variable {I : Type*} [Fintype I]

theorem abs_periodicBarycenterRectangleCounts_sub_le
    {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    (b : I→Bool) {S C : I→Set ℂ} (hS : ∀ i,MeasurableSet (S i)) (hC : ∀ i,MeasurableSet (C i))
    {T : I→Set ℝ} (hT : ∀ i,MeasurableSet (T i)) (D : Set (I→ℕ)) :
    |(μ.map (fun A i ↦ periodicBarycenterCount s z B (barycenterRectangle (b i) (S i) (T i)) A)).real D-
      (μ.map (fun A i ↦ periodicBarycenterCount s z B (barycenterRectangle (b i) (C i) (T i)) A)).real D|≤
      ∫ A,(scaledBandWindowCount s z (⋃ i,S i∆C i) A:ℝ) ∂μ := by
  let E := ⋃ i,S i∆C i
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun i ↦ (hS i).symmDiff (hC i))
  refine (abs_measureReal_map_sub_le_of_agree_outside μ
    (Measurable.of_eval fun i ↦ measurable_periodicBarycenterCount s z hB
      (measurableSet_barycenterRectangle (b i) (hS i) (hT i)))
    (Measurable.of_eval fun i ↦ measurable_periodicBarycenterCount s z hB
      (measurableSet_barycenterRectangle (b i) (hC i) (hT i)))
    (MeasurableSet.of_discrete (s:=D)) (B:={A | scaledBandWindowCount s z E A≠0}) ?_).trans
    (measureReal_scaledBandWindowCount_nonzero_le_mean μ s z hE)
  intro A hA
  have h₀ : scaledBandWindowCount s z E A=0 := not_not.mp hA
  funext i
  apply atomCount_congr_window
  intro j _
  apply mem_barycenterRectangle_congr
  exact fun h ↦ periodicBarycenterAtoms_avoid s z A h₀ j (mem_iUnion.mpr ⟨i,h⟩)

theorem abs_poissonIIDBarycenterRectangleCounts_sub_le_hits
    (μ : Measure (PoissonIIDSample (ℂ×ℝ))) [IsFiniteMeasure μ]
    (b : I→Bool) {S C : I→Set ℂ} (hS : ∀ i,MeasurableSet (S i)) (hC : ∀ i,MeasurableSet (C i))
    {T : I→Set ℝ} (hT : ∀ i,MeasurableSet (T i)) (D : Set (I→ℕ))
    :
    |(μ.map (fun p i ↦ barycenterPoissonCount (barycenterRectangle (b i) (S i) (T i)) p)).real D-
      (μ.map (fun p i ↦ barycenterPoissonCount (barycenterRectangle (b i) (C i) (T i)) p)).real D|≤
      μ.real (poissonIIDHits (Prod.fst ⁻¹' (⋃ i,S i∆C i))) := by
  let E := ⋃ i,S i∆C i
  refine abs_measureReal_map_sub_le_of_agree_outside μ
    (Measurable.of_eval fun i ↦ measurable_barycenterPoissonCount
      (measurableSet_barycenterRectangle (b i) (hS i) (hT i)))
    (Measurable.of_eval fun i ↦ measurable_barycenterPoissonCount
      (measurableSet_barycenterRectangle (b i) (hC i) (hT i)))
    (MeasurableSet.of_discrete (s:=D)) (B:=poissonIIDHits (Prod.fst ⁻¹' E)) ?_
  intro p hp
  funext i
  apply atomCount_congr_window
  intro j _
  apply mem_barycenterRectangle_congr
  intro hj
  apply hp
  exact ⟨j.2.val,j.2.isLt,mem_iUnion.mpr ⟨i,hj⟩⟩

theorem abs_poissonBarycenterRectangleCounts_sub_le
    {B : Set ℂ} (hBb : Bornology.IsBounded B)
    (b : I→Bool) {S C : I→Set ℂ} (hS : ∀ i,MeasurableSet (S i)) (hC : ∀ i,MeasurableSet (C i))
    {T : I→Set ℝ} (hT : ∀ i,MeasurableSet (T i)) (D : Set (I→ℕ))
    (hEb : Bornology.IsBounded (⋃ i,S i∆C i)) :
    let μ := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
    |(μ.map (fun p i ↦ barycenterPoissonCount (barycenterRectangle (b i) (S i) (T i)) p)).real D-
      (μ.map (fun p i ↦ barycenterPoissonCount (barycenterRectangle (b i) (C i) (T i)) p)).real D|≤
      volume.real (⋃ i,S i∆C i) := by
  intro μ
  have hE : MeasurableSet (⋃ i,S i∆C i) := MeasurableSet.iUnion (fun i ↦ (hS i).symmDiff (hC i))
  exact (abs_poissonIIDBarycenterRectangleCounts_sub_le_hits μ b hS hC hT D).trans
    (boundedWindowBarycenterPoissonSampleLaw_real_spectralHits_le hBb hE hEb)

end NHBandPoisson
