module

public import NHBandPoisson.PoissonCenteredMarkCounts
public import NHBandPoisson.NonnegativeMixingAverages

/-! Thresholds of bounded-window marked counts inherit the Gaussian
mixing estimate for the full switch observation. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory Matrix

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem abs_real_unitCenteredMarkThreshold_inter_sub_prod_le {a b : ℝ} {K : Set (ℂ × ℂ)} (hK : MeasurableSet K)
    (hSep : 8 ≤ dist a b) (k l : ℕ) :
    let A := {p | k < poissonUnitCenteredMarkCount a K p}
    let B := {p | l < poissonUnitCenteredMarkCount b K p}
    |law.real (A ∩ B)-law.real A*law.real B| ≤ 4*Real.exp (-(Real.pi*(dist a b)^2/16)) := by
  intro A B
  let c : Fin 2 → ℝ := ![a,b]
  let m : Fin 2 → ℕ := ![k,l]
  let X (i : Fin 2) := poissonLocalCenteredSwitchMeasure (c i) 1
  let E (i : Fin 2) : Set (Measure SegmentSwitchMark) := {M | (m i : ℝ≥0∞) < M (univ ×ˢ K)}
  let S := univ.pi E
  let F (p : State) (i : Fin 2) := X i p
  let ν (i : Fin 2) := law.map (X i)
  have hX (i : Fin 2) : Measurable (X i) := measurable_poissonLocalCenteredSwitchMeasure (c i) 1
  have hF : Measurable F := measurable_pi_iff.mpr hX
  have hE (i : Fin 2) : MeasurableSet (E i) :=
    measurableSet_lt measurable_const (Measure.measurable_coe (MeasurableSet.univ.prod hK))
  have hS : MeasurableSet S := MeasurableSet.univ_pi hE
  have (i : Fin 2) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have hDist (i j : Fin 2) (hij : i ≠ j) : dist a b ≤ dist (c i) (c j) := by
    fin_cases i <;> fin_cases j <;> simp_all [c,dist_comm b a]
  have h := abs_poissonLocalCenteredSwitchLaw_sub_pi_marginals_le_of_sep c (fun _ ↦ 1)
    (R := 1) (d := dist a b) zero_le_one (by simpa only [mul_one] using hSep)
    (fun _ ↦ ⟨zero_le_one,le_rfl⟩) hDist hS
  have hRead (i : Fin 2) : ∀ᵐ p ∂law, X i p ∈ E i ↔ m i < poissonUnitCenteredMarkCount (c i) K p := by
    filter_upwards [ae_poissonUnitCenteredMarkCount_eq (c i) hK] with p hp
    change (m i : ℝ≥0∞) < X i p (univ ×ˢ K) ↔ _
    rw [poissonLocalCenteredSwitchMeasure_prod_eq (c i) 1 hK p,← hp]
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
  have hMarg (i : Fin 2) : (ν i).real (E i) = law.real {p | m i < poissonUnitCenteredMarkCount (c i) K p} := by
    rw [measureReal_def,Measure.map_apply (hX i) (hE i),measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr ((hRead i).mono fun _ hp ↦ propext hp))
  have hProd : (Measure.pi ν).real S = law.real A*law.real B := by
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,Fin.prod_univ_two,← measureReal_def,
      ← measureReal_def,hMarg 0,hMarg 1]
    rfl
  change |(law.map F).real S-(Measure.pi ν).real S| ≤ _ at h
  rw [hJoint,hProd] at h
  simpa only [Fintype.card_fin,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num] using h


def unitCenteredMarkThresholdIndicator (a : ℝ) (K : Set (ℂ × ℂ)) (k : ℕ) : State → ℝ :=
  {p | k < poissonUnitCenteredMarkCount a K p}.indicator (fun _ ↦ 1)

theorem measurableSet_unitCenteredMarkThreshold (a : ℝ) {K : Set (ℂ × ℂ)}
    (hK : MeasurableSet K) (k : ℕ) :
    MeasurableSet {p | k < poissonUnitCenteredMarkCount a K p} :=
  measurableSet_lt measurable_const (measurable_poissonUnitCenteredMarkCount a hK)

theorem memLp_unitCenteredMarkThresholdIndicator (a : ℝ) {K : Set (ℂ × ℂ)}
    (hK : MeasurableSet K) (k : ℕ) :
    MemLp (unitCenteredMarkThresholdIndicator a K k) 2 law := by
  have hm : Measurable (unitCenteredMarkThresholdIndicator a K k) :=
    measurable_const.indicator (measurableSet_unitCenteredMarkThreshold a hK k)
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply ae_of_all
  intro p
  by_cases h : k < poissonUnitCenteredMarkCount a K p <;> simp [unitCenteredMarkThresholdIndicator,h]

theorem covariance_unitCenteredMarkThresholdIndicator_eq (a b : ℝ)
    {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) (k l : ℕ) :
    let A := {p | k < poissonUnitCenteredMarkCount a K p}
    let B := {p | l < poissonUnitCenteredMarkCount b K p}
    cov[unitCenteredMarkThresholdIndicator a K k,unitCenteredMarkThresholdIndicator b K l;law] =
      law.real (A ∩ B)-law.real A*law.real B := by
  intro A B
  have hMul : unitCenteredMarkThresholdIndicator a K k * unitCenteredMarkThresholdIndicator b K l =
      (A ∩ B).indicator (1 : State → ℝ) := by
    funext p
    change A.indicator (fun _ ↦ (1:ℝ)) p * B.indicator (fun _ ↦ (1:ℝ)) p = _
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [ha,hb]
  rw [covariance_eq_sub (memLp_unitCenteredMarkThresholdIndicator a hK k)
    (memLp_unitCenteredMarkThresholdIndicator b hK l),hMul]
  change (∫ p, (A ∩ B).indicator (1 : State → ℝ) p ∂law) -
    (∫ p, A.indicator (1 : State → ℝ) p ∂law)*(∫ p, B.indicator (1 : State → ℝ) p ∂law) = _
  have hA : MeasurableSet A := measurableSet_unitCenteredMarkThreshold a hK k
  have hB : MeasurableSet B := measurableSet_unitCenteredMarkThreshold b hK l
  rw [integral_indicator_one (hA.inter hB),integral_indicator_one hA,integral_indicator_one hB]

theorem abs_covariance_unitCenteredMarkThresholdIndicator_le (a b : ℝ)
    {K : Set (ℂ × ℂ)} (hK : MeasurableSet K) (k l : ℕ) :
    |cov[unitCenteredMarkThresholdIndicator a K k,unitCenteredMarkThresholdIndicator b K l;law]| ≤
      4*Real.exp (Real.pi/2)*Real.exp (-(Real.pi*dist a b/16)) := by
  rw [covariance_unitCenteredMarkThresholdIndicator_eq a b hK]
  by_cases h : 8 ≤ dist a b
  · refine (abs_real_unitCenteredMarkThreshold_inter_sub_prod_le hK h k l).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hSq : dist a b ≤ dist a b ^ 2 := by nlinarith [sq_nonneg (dist a b-1)]
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hSq Real.pi_pos.le]
  · let A := {p | k < poissonUnitCenteredMarkCount a K p}
    let B := {p | l < poissonUnitCenteredMarkCount b K p}
    have hOne : |law.real (A ∩ B)-law.real A * law.real B| ≤ 1 := by
      have hA : law.real A ≤ 1 := measureReal_le_one
      have hB : law.real B ≤ 1 := measureReal_le_one
      have hNonnegA : 0 ≤ law.real A := measureReal_nonneg
      have hNonnegB : 0 ≤ law.real B := measureReal_nonneg
      have hPr : law.real A * law.real B ≤ 1 := by
        simpa only [one_mul] using mul_le_mul hA hB hNonnegB (by norm_num : (0:ℝ) ≤ 1)
      have hAB₀ : 0 ≤ law.real (A ∩ B) := measureReal_nonneg
      have hAB₁ : law.real (A ∩ B) ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg hNonnegA hNonnegB]⟩
    refine hOne.trans ?_
    rw [mul_assoc,← Real.exp_add]
    have he : 0 ≤ Real.pi/2 + -(Real.pi*dist a b/16) := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le]
    have hExp := Real.one_le_exp_iff.mpr he
    linarith

end NHBandPoisson.PlanarPoissonSample
