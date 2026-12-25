module

public import NHBandPoisson.CrossoverArcChronologicalCut

/-! The indicator source restricts precisely the marked insertion times. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

def crossoverArcIntervalMark (d : ℝ) : ℝ→ℂ :=
  (Icc 0 d).indicator (fun _ ↦ 1)

theorem measurable_crossoverArcIntervalMark (d : ℝ) : Measurable (crossoverArcIntervalMark d) :=
  measurable_const.indicator measurableSet_Icc

theorem norm_crossoverArcIntervalMark_le_one (d x : ℝ) : ‖crossoverArcIntervalMark d x‖≤1 := by
  by_cases h : x∈Icc (0:ℝ) d <;> simp [crossoverArcIntervalMark,h]

theorem crossoverArcBridgeMarkProduct_interval (n : ℕ) (reverse : Bool)
    (d : ℝ) (t : V[n]) :
    crossoverArcBridgeMarkProduct reverse (crossoverArcIntervalMark d) t =
      if ∀ i : Fin (n+1), t (if reverse then crossoverArcOrderedPairRight (n+1) i
        else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d then 1 else 0 := by
  classical
  let j (i : Fin (n+1)) := if reverse then crossoverArcOrderedPairRight (n+1) i
    else crossoverArcOrderedPairLeft (n+1) i
  change (∏ i, crossoverArcIntervalMark d (t (j i)))=(if ∀ i, t (j i)∈Icc 0 d then 1 else 0)
  by_cases h : ∀ i, t (j i)∈Icc 0 d
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ ↦ by simp [crossoverArcIntervalMark,h i]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [crossoverArcIntervalMark,hi]

theorem crossoverArc_integral_intervalMark_eq_cut (n : ℕ) (reverse : Bool) (d : ℝ)
    (F : V[n]→ℂ) :
    (∫ t in crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1,
      crossoverArcBridgeMarkProduct reverse (crossoverArcIntervalMark d) t*F t) =
      ∫ t in crossoverArcChronologicalCut n reverse d,F t := by
  let S := crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1
  let M : Set V[n] := {t | crossoverArcBridgeMarkProduct reverse (crossoverArcIntervalMark d) t=1}
  have hM : MeasurableSet M := measurableSet_eq_fun
    (measurable_crossoverArcBridgeMarkProduct reverse _ (measurable_crossoverArcIntervalMark d))
    measurable_const
  have hMiff (t : V[n]) : t∈M ↔
      ∀ i : Fin (n+1), t (if reverse then crossoverArcOrderedPairRight (n+1) i
        else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d := by
    change crossoverArcBridgeMarkProduct reverse (crossoverArcIntervalMark d) t=1 ↔ _
    rw [crossoverArcBridgeMarkProduct_interval]
    by_cases h : ∀ i : Fin (n+1), t (if reverse then crossoverArcOrderedPairRight (n+1) i
      else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d
    · rw [ite_eq_left h]
      exact iff_of_true rfl h
    · rw [ite_eq_right h]
      exact iff_of_false zero_ne_one h
  have hT : M∩S=crossoverArcChronologicalCut n reverse d := by
    ext t
    rw [mem_inter_iff,hMiff]
    exact and_comm
  have hPoint (t : V[n]) :
      crossoverArcBridgeMarkProduct reverse (crossoverArcIntervalMark d) t*F t=M.indicator F t := by
    rw [crossoverArcBridgeMarkProduct_interval]
    by_cases h : ∀ i : Fin (n+1), t (if reverse then crossoverArcOrderedPairRight (n+1) i
      else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d
    · rw [ite_eq_left h,one_mul,indicator_of_mem ((hMiff t).mpr h)]
    · rw [ite_eq_right h,zero_mul,indicator_of_notMem (fun h' ↦ h ((hMiff t).mp h'))]
  simp_rw [hPoint]
  rw [integral_indicator hM,Measure.restrict_restrict hM,hT]

end NHBandPoisson
