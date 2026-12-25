module

public import NHBandPoisson.PoissonRadialGapApproximation
public import NHBandPoisson.WeakObservationLawStability

/-! The radial-area spacings have a joint product law of
independent unit exponentials. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Function Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_radialAreaGap_prefix (k : ℕ) :
    law.map (fun x (i : Fin k) ↦ radialAreaGap x i.val) = Measure.pi (fun _ : Fin k ↦ expMeasure 1) := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hPos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hZero : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν := Measure.pi (fun _ : Fin k ↦ expMeasure 1)
  let C (n : ℕ) (x : State) (i : Fin k) := binWaitingCounts (h n) x i.val
  let D (n : ℕ) (x : Fin k → ℝ) (i : Fin k) := roundedExponentialCount (h n) (x i)
  let S (n : ℕ) (w : Fin k → ℕ) (i : Fin k) : ℝ := (w i : ℝ) * h n
  let Z (x : State) (i : Fin k) := radialAreaGap x i.val
  have hC (n : ℕ) : Measurable (C n) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp (measurable_binWaitingCounts (h n))
  have hD (n : ℕ) : Measurable (D n) := Measurable.of_eval fun i ↦
    (measurable_roundedExponentialCount (h n)).comp (measurable_pi_apply i)
  have hS (n : ℕ) : Measurable (S n) := Measurable.of_eval fun i ↦
    ((Measurable.of_discrete : Measurable (fun m : ℕ ↦ (m : ℝ))).comp (measurable_pi_apply i)).mul_const (h n)
  have hZ : Measurable Z := Measurable.of_eval fun i ↦ measurable_radialAreaGap i.val
  have hEq (n : ℕ) : observationLaw law ((hS n).comp (hC n)) =
      observationLaw ν ((hS n).comp (hD n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change law.map (S n ∘ C n) = ν.map (S n ∘ D n)
    rw [← Measure.map_map (hS n) (hC n), ← Measure.map_map (hS n) (hD n),
      show law.map (C n) = ν.map (D n) from map_law_binWaitingCounts_prefix (hPos n) k]
  have hPois : ∀ᵐ x ∂law, Tendsto (fun n ↦ (S n ∘ C n) x) atTop (𝓝 (Z x)) :=
    (ae_tendsto_binWaitingCounts_mul h hPos hZero).mono fun _ hx ↦
      tendsto_pi_nhds.mpr fun i ↦ hx i.val
  have hExpNonneg : ∀ᵐ x ∂ν, ∀ i : Fin k, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin k ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      ae_expMeasure_one_nonnegative
  have hExp : ∀ᵐ x ∂ν, Tendsto (fun n ↦ (S n ∘ D n) x) atTop (𝓝 x) := by
    filter_upwards [hExpNonneg] with x hx
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun n ↦ dist_roundedExponentialCount_mul_le (hPos n) (hx i)) hZero
  have hPoisLaw := tendsto_observationLaw_of_ae_tendsto law
    (fun n ↦ (hS n).comp (hC n)) hZ hPois
  have hExpLaw := tendsto_observationLaw_of_ae_tendsto ν
    (fun n ↦ (hS n).comp (hD n)) measurable_id hExp
  simp_rw [hEq] at hPoisLaw
  have h : observationLaw law hZ = observationLaw ν measurable_id :=
    tendsto_nhds_unique hPoisLaw hExpLaw
  have he := congrArg ProbabilityMeasure.toMeasure h
  change law.map Z = ν.map id at he
  simpa only [Measure.map_id] using he

theorem measurable_radialAreaGaps : Measurable radialAreaGap :=
  Measurable.of_eval measurable_radialAreaGap

theorem map_law_radialAreaGaps :
    law.map radialAreaGap = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.eq_infinitePi
  intro J T hT
  obtain ⟨n, hn⟩ := J.exists_nat_subset_range
  let f (j : J) : Fin n := ⟨j.val, Finset.mem_range.mp (hn j.property)⟩
  have hf : Injective f := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  let F (x : State) (i : Fin n) := radialAreaGap x i.val
  let R (u : Fin n → ℝ) (j : J) := u (f j)
  let B := univ.pi (fun j : J ↦ T j.val)
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun j : J ↦ hT j.val)
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_radialAreaGap i.val
  have hR : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply (f j)
  have hBox : ((J : Set ℕ).pi T) = {u | (fun j : J ↦ u j.val) ∈ B} := by ext u; simp [B]
  have hMeas : MeasurableSet ((J : Set ℕ).pi T) := by
    rw [hBox]
    have hM : Measurable (fun u : ℕ → ℝ ↦ fun j : J ↦ u j.val) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.val
    exact hM hB
  rw [Measure.map_apply measurable_radialAreaGaps hMeas, hBox]
  change law ((R ∘ F) ⁻¹' B) = _
  rw [← Measure.map_apply (hR.comp hF) hB, ← Measure.map_map hR hF, map_law_radialAreaGap_prefix]
  have he : (Measure.pi (fun _ : Fin n ↦ expMeasure 1)).map R = Measure.pi (fun _ : J ↦ expMeasure 1) := by
    calc
      _ = (Measure.infinitePi (fun _ : Fin n ↦ expMeasure 1)).map R := by rw [Measure.infinitePi_eq_pi]
      _ = Measure.infinitePi (fun _ : J ↦ expMeasure 1) := Measure.map_infinitePi_infinitePi_of_inj hf
      _ = _ := Measure.infinitePi_eq_pi _
  rw [he, Measure.pi_pi]
  exact J.prod_coe_sort (fun i : ℕ ↦ expMeasure 1 (T i))

def cumulativeRadialGaps (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), x i

theorem measurable_cumulativeRadialGaps : Measurable cumulativeRadialGaps :=
  Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i

theorem cumulativeRadialGaps_radialAreaGap (x : State) (j : ℕ) :
    cumulativeRadialGaps (radialAreaGap x) j = radialAreaArrival x j := by
  induction j with
  | zero => simp [cumulativeRadialGaps, radialAreaGap, radialAreaDifferences]
  | succ j ih =>
      change cumulativeRadialGaps (radialAreaGap x) (j + 1) = _
      rw [cumulativeRadialGaps, Finset.sum_range_succ]
      change cumulativeRadialGaps (radialAreaGap x) j + radialAreaGap x (j + 1) = _
      rw [ih, radialAreaGap, radialAreaDifferences, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      ring

theorem map_law_radialAreaArrival_eq_cumulative :
    law.map radialAreaArrival =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map cumulativeRadialGaps := by
  rw [← map_law_radialAreaGaps, Measure.map_map measurable_cumulativeRadialGaps measurable_radialAreaGaps]
  congr 1
  exact funext fun x ↦ (funext (cumulativeRadialGaps_radialAreaGap x)).symm

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

theorem map_law_radialAreaGaps_and_locations :
    law.map (fun x ↦ (PlanarPoissonSample.radialAreaGap (forgetLocations x), nearestLocationMarks x)) =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  let F (x : State) := (PlanarPoissonSample.radialAreaArrival (forgetLocations x), nearestLocationMarks x)
  have hF : Measurable F :=
    (PlanarPoissonSample.measurable_radialAreaArrival.comp measurable_forgetLocations).prodMk
      ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
        (measurable_forgetLocations.prodMk measurable_locationArray))
  have hD : Measurable radialAreaDifferences := continuous_radialAreaDifferences.measurable
  change law.map (Prod.map radialAreaDifferences (id : (ℕ → ℝ) → (ℕ → ℝ)) ∘ F) = _
  rw [← Measure.map_map (hD.prodMap measurable_id) hF, map_law_radialAreaArrivals_and_locations,
    ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id,
    Measure.map_map hD PlanarPoissonSample.measurable_radialAreaArrival]
  exact congrArg (fun μ : Measure (ℕ → ℝ) ↦ μ.prod
    (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw))) PlanarPoissonSample.map_law_radialAreaGaps

end NHBandPoisson.MarkedPoissonSample
