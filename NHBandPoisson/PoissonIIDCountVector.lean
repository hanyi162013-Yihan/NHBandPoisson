module

public import NHBandPoisson.PoissonIIDWindowMean
public import NHBandPoisson.PlanarPoissonIndependentWindowCounts
public import Mathlib.MeasureTheory.Function.Floor

/-! The counts in disjoint measurable cells of a Poisson number of
independent samples are independent Poisson variables. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal

namespace NHBandPoisson

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

def poissonIIDNatWindowCount (D : Set X) (p : PoissonIIDSample X) : ℕ :=
  ((Finset.range p.1).filter (fun j ↦ p.2 j ∈ D)).card

theorem poissonIIDNatWindowCount_toENNReal (D : Set X) (p : PoissonIIDSample X) :
    (poissonIIDNatWindowCount D p : ℝ≥0∞) = poissonIIDWindowCount D p := by
  rw [poissonIIDNatWindowCount, Finset.card_filter, Nat.cast_sum, poissonIIDWindowCount]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p.2 j ∈ D <;> simp [hj]

theorem measurable_poissonIIDNatWindowCount {D : Set X} (hD : MeasurableSet D) :
    Measurable (poissonIIDNatWindowCount D) := by
  have h : (fun p ↦ ⌊(poissonIIDWindowCount D p).toReal⌋₊) = poissonIIDNatWindowCount D := by
    funext p
    rw [← poissonIIDNatWindowCount_toENNReal, ENNReal.toReal_natCast, Nat.floor_natCast]
  rw [← h]
  exact (measurable_poissonIIDWindowCount hD).ennreal_toReal.nat_floor

def poissonIIDCountVectorLaw (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (D : I → Set X) :
    Measure (I → ℕ) :=
  (poissonIIDLaw r ν).map (fun p i ↦ poissonIIDNatWindowCount (D i) p)

def poissonIIDWindowStep (D : I → Set X) (t : I → ℝ) (x : X) : ℝ :=
  ∑ i, t i * (D i).indicator (1 : X → ℝ) x

theorem integral_poissonIIDCountVectorLaw_laplace (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {D : I → Set X} (hD : ∀ i, MeasurableSet (D i)) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ k, Real.exp (-(∑ i, t i * (k i : ℝ))) ∂poissonIIDCountVectorLaw r ν D) =
      Real.exp (-(r * ∫ x, 1 - Real.exp (-poissonIIDWindowStep D t x) ∂ν)) := by
  have hCount : Measurable (fun (p : PoissonIIDSample X) i ↦ poissonIIDNatWindowCount (D i) p) :=
    Measurable.of_eval fun i ↦ measurable_poissonIIDNatWindowCount (hD i)
  have hMeas : Measurable (fun k : I → ℕ ↦ Real.exp (-(∑ i, t i * (k i : ℝ)))) := Measurable.of_discrete
  have hF : Measurable (poissonIIDWindowStep D t) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (measurable_const.indicator (hD i)).const_mul (t i)
  have hF₀ (x : X) : 0 ≤ poissonIIDWindowStep D t x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  unfold poissonIIDCountVectorLaw
  rw [integral_map hCount.aemeasurable hMeas.aestronglyMeasurable,
    ← integral_poissonIIDLaplace r ν hF hF₀]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hCountEq (i : I) : (poissonIIDNatWindowCount (D i) p : ℝ) =
      ∑ j ∈ Finset.range p.1, (D i).indicator (1 : X → ℝ) (p.2 j) := by
    rw [poissonIIDNatWindowCount, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : p.2 j ∈ D i <;> simp [hj]
  unfold poissonIIDLaplace poissonIIDWindowStep
  simp_rw [hCountEq, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem poissonIIDCountVectorLaw_eq_product (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {D : I → Set X} (hD : ∀ i, MeasurableSet (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    poissonIIDCountVectorLaw r ν D =
      Measure.pi (fun i ↦ poissonMeasure (((r : ℝ≥0∞) * ν (D i)).toNNReal)) := by
  let M := poissonIIDCountVectorLaw r ν D
  have hCount : Measurable (fun (p : PoissonIIDSample X) i ↦ poissonIIDNatWindowCount (D i) p) :=
    Measurable.of_eval fun i ↦ measurable_poissonIIDNatWindowCount (hD i)
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hCount.aemeasurable).mpr inferInstance
  change M = _
  apply measure_eq_of_countVectorLaplace
  intro m
  let t (i : I) := (m i : ℝ)
  have hStep (x : X) : 1 - Real.exp (-poissonIIDWindowStep D t x) =
      ∑ i, (D i).indicator (1 : X → ℝ) x * (1 - Real.exp (-t i)) := by
    by_cases hx : ∃ i, x ∈ D i
    · obtain ⟨i, hi⟩ := hx
      have hNo (j : I) (hj : j ≠ i) : x ∉ D j :=
        fun hjx ↦ (Set.disjoint_left.mp (hDis hj)) hjx hi
      unfold poissonIIDWindowStep
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        simp [hNo j hj]
      · simp
      · intro j _ hj
        simp [hNo j hj]
      · simp
    · push Not at hx
      simp [poissonIIDWindowStep, Set.indicator_of_notMem (hx _)]
  have hI (i : I) : Integrable (fun x ↦ (D i).indicator (1 : X → ℝ) x * (1 - Real.exp (-t i))) ν :=
    ((integrable_const _).indicator (hD i)).mul_const _
  have hInt (i : I) : (∫ x, (D i).indicator (1 : X → ℝ) x * (1 - Real.exp (-t i)) ∂ν) =
      (ν (D i)).toReal * (1 - Real.exp (-t i)) := by
    rw [integral_mul_const, integral_indicator_one (hD i)]
    rfl
  change (∫ k, Real.exp (-(∑ i, t i * (k i : ℝ))) ∂poissonIIDCountVectorLaw r ν D) = _
  rw [integral_poissonIIDCountVectorLaw_laplace r ν hD t (fun i ↦ Nat.cast_nonneg _)]
  simp_rw [hStep]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
  simp_rw [hInt]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hProd (k : I → ℕ) : Real.exp (-(∑ i, t i * (k i : ℝ))) = ∏ i, Real.exp (-t i) ^ k i := by
    simp_rw [← Real.exp_nat_mul, mul_neg, mul_comm (_ : ℝ) (t _)]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  change _ = ∫ k : I → ℕ, Real.exp (-(∑ i, t i * (k i : ℝ))) ∂
    Measure.pi (fun i ↦ poissonMeasure (((r : ℝ≥0∞) * ν (D i)).toNNReal))
  simp_rw [hProd]
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ Real.exp (-t i) ^ k)]
  simp_rw [PlanarPoissonWindow.integral_poisson_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal]
  congr 1
  ring

end NHBandPoisson
