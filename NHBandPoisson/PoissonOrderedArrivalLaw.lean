module

public import NHBandPoisson.PoissonOrderedSpectralAtoms
public import NHBandPoisson.RadialAreaArrivalTails

/-! Exact distribution of the ordered Poisson arrival times on
the radial area scale, together with their independent location marks. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric Function
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def borelWindowCount (B : Set ℂ) (x : State) : ℕ :=
  ⌊(atoms x B).toReal⌋₊

theorem measurable_borelWindowCount {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (borelWindowCount B) :=
  (measurable_atoms_apply hB).ennreal_toReal.nat_floor

theorem atoms_apply_eq_borelWindowCount {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (x : State) : atoms x B = (borelWindowCount B x : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := exists_nat_atoms_apply_of_bounded x hB hBb
  rw [borelWindowCount, hn, ENNReal.toReal_natCast, Nat.floor_natCast]

theorem map_law_borelWindowCount {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.map (borelWindowCount B) = poissonMeasure (volume B).toNNReal := by
  let U (_ : Fin 1) := B
  let F x (i : Fin 1) := borelWindowCount (U i) x
  have hF : Measurable F := Measurable.of_eval (fun _ ↦ measurable_borelWindowCount hB)
  have hDis : ∀ i j : Fin 1, i ≠ j → volume (U i ∩ U j) = 0 :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  change law.map (eval (0 : Fin 1) ∘ F) = _
  rw [← Measure.map_map (measurable_pi_apply 0) hF]
  change (borelWindowCountVectorLaw U).map (eval (0 : Fin 1)) = _
  rw [borelWindowCountVectorLaw_eq_product (fun _ ↦ hB) (fun _ ↦ hBb) hDis]
  exact (measurePreserving_eval (μ := fun i : Fin 1 ↦ poissonMeasure (volume (U i)).toNNReal) 0).map_eq

def radialAreaArrival (x : State) (k : ℕ) : ℝ :=
  radialArea (radialSpectralPoint x k)

theorem measurable_radialAreaArrival : Measurable radialAreaArrival :=
  Measurable.of_eval fun k ↦ continuous_radialArea.measurable.comp (measurable_radialSpectralPoint k)

theorem ae_radialAreaArrival_ge_iff_count {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∀ᵐ x ∂law, t ≤ radialAreaArrival x k ↔ borelWindowCount (radialArea ⁻¹' Iio t) x ≤ k := by
  filter_upwards [ae_radialLabel_strictMono_and_range, ae_atoms_eq_sum_radialSpectralPoint] with x hOrder hAtoms
  have he : t ≤ radialAreaArrival x k ↔ Real.sqrt (t / Real.pi) ≤ ‖radialSpectralPoint x k‖ := by
    rw [radialAreaArrival, radialArea, mul_comm, ← div_le_iff₀ Real.pi_pos]
    simpa only [Real.sq_sqrt (div_nonneg ht Real.pi_pos.le)] using
      (sq_le_sq₀ (Real.sqrt_nonneg (t / Real.pi)) (norm_nonneg (radialSpectralPoint x k)))
  rw [he, radialArea_preimage_Iio ht, le_radialSpectralPoint_norm_iff_atoms_ball_le x hOrder.1 hAtoms,
    atoms_apply_eq_borelWindowCount measurableSet_ball isBounded_ball]
  exact_mod_cast (show borelWindowCount (ball 0 (Real.sqrt (t / Real.pi))) x ≤ k ↔
    borelWindowCount (ball 0 (Real.sqrt (t / Real.pi))) x ≤ k from Iff.rfl)

theorem real_law_radialAreaArrival_ge {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    law.real {x | t ≤ radialAreaArrival x k} = unitPoissonArrivalTail (k + 1) t := by
  let B := radialArea ⁻¹' Iio t
  have hB : MeasurableSet B := continuous_radialArea.measurable measurableSet_Iio
  have hBb : Bornology.IsBounded B := by
    rw [show B = ball (0 : ℂ) (Real.sqrt (t / Real.pi)) from radialArea_preimage_Iio ht]
    exact isBounded_ball
  have he : law {x | t ≤ radialAreaArrival x k} = law ((borelWindowCount B) ⁻¹' Iic k) :=
    measure_congr ((ae_radialAreaArrival_ge_iff_count ht k).mono fun x hx ↦
      propext (show (x ∈ {x | t ≤ radialAreaArrival x k}) ↔ x ∈ (borelWindowCount B) ⁻¹' Iic k from hx))
  rw [measureReal_def, he, ← Measure.map_apply (measurable_borelWindowCount hB) measurableSet_Iic,
    map_law_borelWindowCount hB hBb]
  let a := (volume B).toNNReal
  have ha : (a : ℝ) = t := by
    change (volume B).toReal = t
    rw [show B = ball (0 : ℂ) (Real.sqrt (t / Real.pi)) from radialArea_preimage_Iio ht, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.coe_toReal, NNReal.coe_real_pi, Real.sq_sqrt (div_nonneg ht Real.pi_pos.le),
      div_mul_cancel₀ _ Real.pi_ne_zero]
  have hI : Iic k = (Finset.range (k + 1) : Set ℕ) := by ext n; simp
  change (poissonMeasure a).real (Iic k) = _
  rw [hI, ← sum_measureReal_singleton (μ := poissonMeasure a)]
  unfold unitPoissonArrivalTail
  simp_rw [poissonMeasure_real_singleton, ha]

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

theorem map_law_radialAreaArrivals_and_locations :
    law.map (fun x ↦ (PlanarPoissonSample.radialAreaArrival (forgetLocations x), nearestLocationMarks x)) =
      (PlanarPoissonSample.law.map PlanarPoissonSample.radialAreaArrival).prod
        (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)) := by
  let F (x : State) := (forgetLocations x, nearestLocationMarks x)
  have hF : Measurable F :=
    measurable_forgetLocations.prodMk ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray))
  let G := Prod.map PlanarPoissonSample.radialAreaArrival (id : (ℕ → ℝ) → (ℕ → ℝ))
  change law.map (G ∘ F) = _
  rw [← Measure.map_map (PlanarPoissonSample.measurable_radialAreaArrival.prodMap measurable_id) hF,
    map_law_nearestLocationMarks]
  rw [← Measure.map_prod_map _ _ PlanarPoissonSample.measurable_radialAreaArrival measurable_id, Measure.map_id]

end NHBandPoisson.MarkedPoissonSample
