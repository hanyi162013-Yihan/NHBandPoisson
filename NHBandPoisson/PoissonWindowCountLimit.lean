module

public import NHBandPoisson.PlanarWindowCountEvents
public import NHBandPoisson.OpenChainPoissonLimit

/-! Explicit joint probabilities of finitely many unfolded eigenvalue counts. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

/-- Number of labeled points in a window, including multiplicities. -/
noncomputable def finitePointWindowCount {J : Type*} [Fintype J] (x : J→ℂ) (B : Set ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j ↦ x j∈B)).card

theorem measure_ofFinite_eq_windowCount {J : Type*} [Fintype J]
    (x : J→ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (PlanarVagueMeasure.ofFinite x).measure B=(finitePointWindowCount x B:ℝ≥0∞) := by
  classical
  change (∑ j : J,Measure.dirac (x j)) B=_
  rw [Measure.finsetSum_apply,finitePointWindowCount,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : x j∈B
  · rw [Measure.dirac_apply' _ hB,Set.indicator_of_mem hj,ite_eq_left hj,Pi.one_apply,Nat.cast_one]
  · rw [Measure.dirac_apply' _ hB,Set.indicator_of_notMem hj,ite_eq_right hj,Nat.cast_zero]

/-- The actual count of unfolded eigenvalues in a prescribed window. -/
noncomputable def scaledBandWindowCount {W L : ℕ} (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) : ℕ :=
  finitePointWindowCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) B

theorem scaledBandWindowCount_eq_sum {W L : ℕ} (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) :
    scaledBandWindowCount s z B A=
      ∑ j,B.indicator (1 : ℂ→ℕ) ((s:ℂ)*(orderedEigenvalues A j-z)) := by
  classical
  unfold scaledBandWindowCount finitePointWindowCount
  rw [Finset.card_filter]
  rfl

theorem scaledBandWindowCount_cast_eq_sum {W L : ℕ} (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) :
    (scaledBandWindowCount s z B A:ℝ)=
      ∑ j,B.indicator (1:ℂ→ℝ) ((s:ℂ)*(orderedEigenvalues A j-z)) := by
  classical
  rw [scaledBandWindowCount_eq_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  let w := (s:ℂ)*(orderedEigenvalues A j-z)
  change (↑(B.indicator (1:ℂ→ℕ) w):ℝ)=B.indicator (1:ℂ→ℝ) w
  by_cases hw : w∈B <;> simp [hw]

theorem scaledBandSpectralPointProcessLaw_windowCountEvent {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (k : I→ℕ) :
    (scaledBandSpectralPointProcessLaw μ s z:Measure PlanarVagueMeasure) (planarWindowCountEvent B k)=
      μ {A | ∀ i,scaledBandWindowCount s z (B i) A=k i} := by
  let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_pi_iff.mpr fun j ↦
    (measurable_orderedEigenvalues.eval (a:=j)).sub_const z |>.const_mul (s:ℂ)
  have hY : Measurable (PlanarVagueMeasure.ofFinite ∘ X) :=
    PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX
  change (μ.map (PlanarVagueMeasure.ofFinite ∘ X)) (planarWindowCountEvent B k)=_
  rw [Measure.map_apply hY (measurableSet_planarWindowCountEvent hB k)]
  congr 1
  ext A
  have hNat (i : I) :
      (PlanarVagueMeasure.ofFinite (X A)).measure.real (B i)=(scaledBandWindowCount s z (B i) A:ℝ) := by
    rw [measureReal_def,measure_ofFinite_eq_windowCount (X A) (hB i).measurableSet,ENNReal.toReal_natCast]
    rfl
  exact mem_planarWindowCountEvent_iff hNat

theorem tendsto_scaledBandWindowCountProbabilities
    {W L : ℕ→ℕ} (μ : ∀ n : ℕ,Measure (BandMatrix (W n) (L n)))
    [∀ n,IsProbabilityMeasure (μ n)]
    (s : ℕ→ℝ) (z : ℕ→ℂ)
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw))
    {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (hNull : ∀ i,volume (frontier (B i))=0) (k : I→ℕ) :
    Tendsto (fun n ↦ μ n {A | ∀ i,scaledBandWindowCount (s n) (z n) (B i) A=k i})
      atTop (𝓝 ((unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k))) := by
  have hLim := tendsto_planarWindowCountProbabilities h hB hNull k
  simpa only [scaledBandSpectralPointProcessLaw_windowCountEvent _ _ _ hB] using hLim

/-- Convergence of every prescribed vector of window counts at moving bulk
centers, for a specified periodic or open Gaussian matrix law. -/
def BulkPoissonWindowCountLimit (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ (r : ℕ) (B : Fin r→Set ℂ) (k : Fin r→ℕ),
      (∀ i,IsCompact (B i)) → (∀ i,volume (frontier (B i))=0) →
      Tendsto (fun n ↦ M (W n) (L n) {A | ∀ i,scaledBandWindowCount
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n) (B i) A=k i})
        atTop (𝓝 ((unitPlanarPoissonLaw:Measure PlanarVagueMeasure) (planarWindowCountEvent B k)))

theorem bulkPoissonWindowCounts_of_pointProcess {ν : ℕ→ℂ→ℝ} (h : BulkPoissonPointProcessLimit ν) :
    BulkPoissonWindowCountLimit matrixLaw ν := by
  intro δ hδ hδ' W L z hW hL hZ hN hScale r B k hB hNull
  exact tendsto_scaledBandWindowCountProbabilities (fun n ↦ matrixLaw (W n) (L n)) _ z
    (h δ hδ hδ' W L z hW hL hZ hN hScale) hB hNull k

theorem openBulkPoissonWindowCounts_of_pointProcess {ν : ℕ→ℂ→ℝ} (h : OpenChainPoissonLimit ν) :
    BulkPoissonWindowCountLimit openMatrixLaw ν := by
  intro δ hδ hδ' W L z hW hL hZ hN hScale r B k hB hNull
  exact tendsto_scaledBandWindowCountProbabilities (fun n ↦ openMatrixLaw (W n) (L n)) _ z
    ((h δ hδ hδ' W L hW hL hN hScale).2 z hZ) hB hNull k

end NHBandPoisson
