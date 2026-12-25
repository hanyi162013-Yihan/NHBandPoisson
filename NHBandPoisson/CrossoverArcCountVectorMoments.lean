module

public import NHBandPoisson.CrossoverArcShiftedCountKernel
public import NHBandPoisson.IndependentCountVectorMomentError

/-! Identify the coordinate means and the union count of an actual
shifted arc pencil with its conditional count-vector law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ} {I : Type*} [Fintype I]

theorem crossoverArcShiftedWindowCount_le_roots
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L → ℂ)
    {ε : ℂ} (hε : ε≠0) (hp : crossoverRingArcPencilPolynomial A X a ε≠0)
    (D : Set ℂ) (t : ℂ) :
    crossoverArcShiftedWindowCount A a ε D (X,t)≤
      (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset.card := by
  classical
  have h := crossoverArcWindowEquationCount_shifted_eq_sum A X a hε hp D t
  change crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*t,X)) a ε D≤_
  suffices (crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*t,X)) a ε D:ℝ≥0∞)≤
      ((crossoverRingArcPencilPolynomial A X a ε).roots.toFinset.card:ℝ≥0∞) by
    exact_mod_cast this
  rw [h]
  calc
    _ ≤ ∑ _ ∈ (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,(1:ℝ≥0∞) :=
      Finset.sum_le_sum fun z _ ↦ by by_cases hz : z+t∈D <;> simp [hz]
    _ = _ := by simp

theorem integrable_crossoverArcShiftedCountKernel_coord
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L → ℂ)
    {ε : ℂ} (hε : ε≠0) (hp : crossoverRingArcPencilPolynomial A X a ε≠0)
    {m : ℝ} (hm : 0<m) {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) (i : I) :
    Integrable (fun k : I → ℕ ↦ (k i:ℝ)) (crossoverArcShiftedCountKernel A a ε m hD X) := by
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift m) := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  let F (t : ℂ) (i : I) := crossoverArcShiftedWindowCount A a ε (D i) (X,t)
  have hF : Measurable F := Measurable.of_eval fun i ↦
    (measurable_crossoverArcShiftedWindowCount A a ε (hD i)).comp (measurable_const.prodMk measurable_id)
  have hEval : Measurable (fun k : I → ℕ ↦ (k i:ℝ)) := Measurable.of_discrete
  change Integrable (fun k : I → ℕ ↦ (k i:ℝ)) ((crossoverArcUniformDiskShift m).map F)
  apply (integrable_map_measure hEval.aestronglyMeasurable hF.aemeasurable).mpr
  refine (integrable_const ((crossoverRingArcPencilPolynomial A X a ε).roots.toFinset.card:ℝ)).mono'
    (hEval.comp hF).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  change ‖(crossoverArcShiftedWindowCount A a ε (D i) (X,t):ℝ)‖≤_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast crossoverArcShiftedWindowCount_le_roots A X a hε hp (D i) t

theorem ae_crossoverArcShiftedCountKernel_coordinateMean (hW : 0<W)
    (A : Finset (Fin L)) (a : Fin L → ℂ) {ε : ℂ} (hε : ε≠0)
    {m d : ℝ} (hm : 0<m) (hd : 0<d) {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) :
    ∀ᵐ X ∂matrixLaw W L,∀ i,
      countVectorCoordinateMean (crossoverArcShiftedCountKernel A a ε m hD X) i =
        ∫ u in D i,crossoverRingArcDiskShiftIntensity A a ε m d (X,u) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [ae_integral_crossoverArcShiftedWindowCount_eq_intensity hW A a hε hm hd (hD i)] with X hX
  let F (t : ℂ) (i : I) := crossoverArcShiftedWindowCount A a ε (D i) (X,t)
  have hF : Measurable F := Measurable.of_eval fun i ↦
    (measurable_crossoverArcShiftedWindowCount A a ε (hD i)).comp (measurable_const.prodMk measurable_id)
  have hEval : Measurable (fun k : I → ℕ ↦ (k i:ℝ)) := Measurable.of_discrete
  change (∫ k : I → ℕ,(k i:ℝ) ∂(crossoverArcUniformDiskShift m).map F)=_
  rw [integral_map hF.aemeasurable hEval.aestronglyMeasurable]
  exact hX

theorem crossoverArcShiftedWindowCount_iUnion
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L → ℂ)
    {ε : ℂ} (hε : ε≠0) (hp : crossoverRingArcPencilPolynomial A X a ε≠0)
    (D : I → Set ℂ) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (t : ℂ) :
    crossoverArcShiftedWindowCount A a ε (⋃ i,D i) (X,t)=
      countVectorTotal (fun i ↦ crossoverArcShiftedWindowCount A a ε (D i) (X,t)) := by
  classical
  let Z := (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset
  have hSum (E : Set ℂ) : (crossoverArcShiftedWindowCount A a ε E (X,t):ℝ≥0∞) =
      ∑ z∈Z,E.indicator (fun _ ↦ (1:ℝ≥0∞)) (z+t) :=
    crossoverArcWindowEquationCount_shifted_eq_sum A X a hε hp E t
  suffices (crossoverArcShiftedWindowCount A a ε (⋃ i,D i) (X,t):ℝ≥0∞)=
      (countVectorTotal (fun i ↦ crossoverArcShiftedWindowCount A a ε (D i) (X,t)):ℝ≥0∞) by
    exact_mod_cast this
  simp only [countVectorTotal,Nat.cast_sum,hSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : ∃ i,z+t∈D i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi,Set.mem_iUnion.mpr ⟨i,hi⟩]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hz ↦ (Set.disjoint_left.mp (hDis hj)) hz hi) _
    · simp
  · push Not at h
    simp [h]

end NHBandPoisson
