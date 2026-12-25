module

public import NHBandPoisson.MarkedRectangleWindowCounts
public import NHBandPoisson.FiniteObservationVagueTopology
public import NHBandPoisson.PoissonIIDCountVector

/-! In the marked Poisson sample, disjoint spectral-location cells
have independent counts with product intensity. Both orientations
read the same underlying marked points. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal NNReal

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def markedPairIntensity : Measure (ℂ × ℝ) := (volume : Measure ℂ).prod uniformBlockLocationLaw

theorem finiteBarycenterPoisson_measure_orientedPairWindow (p : PoissonIIDSample (ℂ × ℝ))
    (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    ((barycenterPoissonObservation p).finiteMeasure : Measure OrientedBarycenterPoint) ({b} ×ˢ D) =
      (poissonIIDNatWindowCount D p : ℝ≥0∞) := by
  change (∑ i : Bool × Fin p.1, Measure.dirac (i.1, p.2 i.2.val)) ({b} ×ˢ D) = _
  rw [Measure.finsetSum_apply, Fintype.sum_prod_type, Finset.sum_eq_single b,
    poissonIIDNatWindowCount_toENNReal, poissonIIDWindowCount,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ D.indicator (1 : ℂ × ℝ → ℝ≥0∞) (p.2 j)) p.1]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Measure.dirac_apply' _ ((measurableSet_singleton b).prod hD)]
    by_cases hj : p.2 j.val ∈ D
    · rw [indicator_of_mem (show (b, p.2 j.val) ∈ {b} ×ˢ D from ⟨mem_singleton _, hj⟩), indicator_of_mem hj]
      rfl
    · rw [indicator_of_notMem (show (b, p.2 j.val) ∉ {b} ×ˢ D from fun h ↦ hj h.2),
        indicator_of_notMem hj]
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro j _
    rw [Measure.dirac_apply' _ ((measurableSet_singleton b).prod hD),
      indicator_of_notMem (show (c, p.2 j.val) ∉ {b} ×ˢ D from fun h ↦ hc h.1)]
  · simp

theorem markedVagueCount_finiteBarycenterPoisson_eq (p : PoissonIIDSample (ℂ × ℝ))
    (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    markedVagueCount ({b} ×ˢ D) (finite (barycenterPoissonObservation p)) = poissonIIDNatWindowCount D p := by
  change ⌊(((barycenterPoissonObservation p).finiteMeasure : Measure OrientedBarycenterPoint) ({b} ×ˢ D)).toReal⌋₊ = _
  rw [finiteBarycenterPoisson_measure_orientedPairWindow p b hD, ENNReal.toReal_natCast, Nat.floor_natCast]

namespace FinitePlanarPoisson

theorem rate_smul_positions (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (rate σ : ℝ≥0∞) • positions σ = σ := by
  rw [rate, ENNReal.coe_toNNReal (measure_ne_top σ univ)]
  by_cases h : σ univ = 0
  · simp [Measure.measure_univ_eq_zero.mp h]
  · rw [positions, ite_eq_right h, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top σ univ), one_smul]

end FinitePlanarPoisson

namespace MarkedPoissonSample

variable {I : Type*} [Fintype I]

def orientedPairCountVectorLaw (b : I → Bool) (D : I → Set (ℂ × ℝ)) : Measure (I → ℕ) :=
  law.map (fun x i ↦ markedVagueCount ({b i} ×ˢ D i) (configuration x))

theorem orientedPairCountVectorLaw_eq_boundedIID
    (b : I → Bool) {D : I → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hSub : ∀ i, D i ⊆ B ×ˢ univ) :
    let σ := (volume : Measure ℂ).restrict B
    let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
    orientedPairCountVectorLaw b D =
      poissonIIDCountVectorLaw (FinitePlanarPoisson.rate σ)
        ((FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw) D := by
  intro σ hFin
  let O := boundedWindowObservation B hBb
  let A (p : BarycenterObservation) (i : I) := markedVagueCount ({b i} ×ˢ D i) (finite p)
  have hA : Measurable A := Measurable.of_eval fun i ↦
    (measurable_markedVagueCount ((measurableSet_singleton (b i)).prod (hD i))).comp FiniteBorelObservation.continuous_finite.measurable
  have hO : Measurable O := measurable_boundedWindowObservation hB hBb
  have hFun (x : State) (i : I) : markedVagueCount ({b i} ×ˢ D i) (configuration x) = A (O x) i := by
    have hW : MeasurableSet ({b i} ×ˢ D i) := (measurableSet_singleton _).prod (hD i)
    let E := (fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B
    have hIn : ({b i} ×ˢ D i) ⊆ E := fun p hp ↦ (hSub i hp.2).1
    change ⌊((atoms x) ({b i} ×ˢ D i)).toReal⌋₊ =
      ⌊(((O x).finiteMeasure : Measure OrientedBarycenterPoint) ({b i} ×ˢ D i)).toReal⌋₊
    rw [measure_boundedWindowObservation x hB hBb, Measure.restrict_apply hW, inter_eq_left.mpr hIn]
  have hMap := congrArg ProbabilityMeasure.toMeasure (boundedWindowObservationLaw_eq hB hBb)
  change law.map O = (boundedWindowBarycenterPoissonSampleLaw B hBb : Measure _).map barycenterPoissonObservation at hMap
  change law.map (fun x i ↦ markedVagueCount ({b i} ×ˢ D i) (configuration x)) = _
  rw [show (fun x i ↦ markedVagueCount ({b i} ×ˢ D i) (configuration x)) = A ∘ O
      from funext (fun x ↦ funext (hFun x)),
    ← Measure.map_map hA hO, hMap, Measure.map_map hA continuous_barycenterPoissonObservation.measurable]
  change (poissonIIDLaw (FinitePlanarPoisson.rate σ)
      ((FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw)).map (A ∘ barycenterPoissonObservation) =
    (poissonIIDLaw (FinitePlanarPoisson.rate σ)
      ((FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw)).map (fun p i ↦ poissonIIDNatWindowCount (D i) p)
  congr 1
  funext p i
  exact markedVagueCount_finiteBarycenterPoisson_eq p (b i) (hD i)

theorem orientedPairCountVectorLaw_eq_product
    (b : I → Bool) {D : I → Set (ℂ × ℝ)} (hD : ∀ i, MeasurableSet (D i))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hSub : ∀ i, D i ⊆ B ×ˢ univ)
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    orientedPairCountVectorLaw b D =
      Measure.pi (fun i ↦ poissonMeasure (markedPairIntensity (D i)).toNNReal) := by
  let σ := (volume : Measure ℂ).restrict B
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let ν := (FinitePlanarPoisson.positions σ).prod uniformBlockLocationLaw
  have h := orientedPairCountVectorLaw_eq_boundedIID b hD hB hBb hSub
  change orientedPairCountVectorLaw b D = poissonIIDCountVectorLaw (FinitePlanarPoisson.rate σ) ν D at h
  rw [h, poissonIIDCountVectorLaw_eq_product _ _ hD hDis]
  have hMeasure : (FinitePlanarPoisson.rate σ : ℝ≥0∞) • ν =
      markedPairIntensity.restrict (B ×ˢ univ) := by
    unfold ν markedPairIntensity
    rw [← Measure.prod_smul_left, FinitePlanarPoisson.rate_smul_positions]
    exact Measure.restrict_prod_eq_prod_univ B
  have hCell (i : I) : (FinitePlanarPoisson.rate σ : ℝ≥0∞) * ν (D i) = markedPairIntensity (D i) := by
    change ((FinitePlanarPoisson.rate σ : ℝ≥0∞) • ν) (D i) = _
    rw [hMeasure, Measure.restrict_apply (hD i), inter_eq_left.mpr (hSub i)]
  simp_rw [hCell]

end MarkedPoissonSample

end NHBandPoisson
