module

public import NHBandPoisson.PoissonLineSwitchCountAdditivity

/-! The Gaussian window bound controls covariances between any two
unit-count threshold events, uniformly over the thresholds. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem abs_real_unitSwitchThreshold_inter_sub_prod_le {a b : ℝ} (hSep : 8 ≤ dist a b) (k l : ℕ) :
    let A := {p | k < poissonUnitSwitchCount a p}
    let B := {p | l < poissonUnitSwitchCount b p}
    |law.real (A ∩ B)-law.real A*law.real B| ≤ 4*Real.exp (-(Real.pi*(dist a b)^2/16)) := by
  intro A B
  let c : Fin 2 → ℝ := ![a,b]
  let m : Fin 2 → ℕ := ![k,l]
  let X (i : Fin 2) := poissonLocalLineSwitchMeasure (c i) 1
  let E (i : Fin 2) : Set (Measure ℝ) := {M | (m i : ℝ≥0∞) < M univ}
  let S := univ.pi E
  let F (p : State) (i : Fin 2) := X i p
  let ν (i : Fin 2) := law.map (X i)
  have hX (i : Fin 2) : Measurable (X i) := measurable_poissonLocalLineSwitchMeasure (c i) 1
  have hF : Measurable F := measurable_pi_iff.mpr hX
  have hE (i : Fin 2) : MeasurableSet (E i) :=
    measurableSet_lt measurable_const (Measure.measurable_coe MeasurableSet.univ)
  have hS : MeasurableSet S := MeasurableSet.univ_pi hE
  haveI (i : Fin 2) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have hDist (i j : Fin 2) (hij : i ≠ j) : dist a b ≤ dist (c i) (c j) := by
    fin_cases i <;> fin_cases j <;> simp_all [c,dist_comm b a]
  have h := abs_poissonLocalLineSwitchLaw_sub_pi_marginals_le_of_sep c (fun _ ↦ 1)
    (R := 1) (d := dist a b) zero_le_one (by simpa only [mul_one] using hSep)
    (fun _ ↦ ⟨zero_le_one,le_rfl⟩) hDist hS
  have hRead (i : Fin 2) : ∀ᵐ p ∂law, X i p ∈ E i ↔ m i < poissonUnitSwitchCount (c i) p := by
    filter_upwards [ae_poissonLocalLineSwitchMeasure_univ_eq_unit (c i)] with p hp
    change (m i : ℝ≥0∞) < X i p univ ↔ _
    rw [hp]
    exact_mod_cast Iff.rfl
  have hJoint : (law.map F).real S = law.real (A ∩ B) := by
    rw [measureReal_def,Measure.map_apply hF hS,measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hRead 0,hRead 1] with p h₀ h₁
    change (F p ∈ S) = (p ∈ A ∩ B)
    apply propext
    simp only [S,F,Set.mem_pi,mem_univ,true_implies,Fin.forall_fin_two,mem_inter_iff,A,B,mem_ofPred_eq,
      h₀,h₁,c,m,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  have hMarg (i : Fin 2) : (ν i).real (E i) = law.real {p | m i < poissonUnitSwitchCount (c i) p} := by
    rw [measureReal_def,Measure.map_apply (hX i) (hE i),measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr ((hRead i).mono fun _ hp ↦ propext hp))
  have hProd : (Measure.pi ν).real S = law.real A*law.real B := by
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,Fin.prod_univ_two,← measureReal_def,
      ← measureReal_def,hMarg 0,hMarg 1]
    rfl
  change |(law.map F).real S-(Measure.pi ν).real S| ≤ _ at h
  rw [hJoint,hProd] at h
  simpa only [Fintype.card_fin,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num] using h

end NHBandPoisson.PlanarPoissonSample
