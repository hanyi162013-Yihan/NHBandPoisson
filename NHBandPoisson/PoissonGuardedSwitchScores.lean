module

public import NHBandPoisson.PlanarPoissonOverlapCovariance
public import NHBandPoisson.PoissonNearestAtomCoincidenceBounds
public import NHBandPoisson.ProductInsertionScore

/-! A score supported on a guarded configuration compares an empty
central disk with a disk containing one point. Its mean is zero and
its absolute value is bounded by one. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def guardedSwitchLeft (c : ℝ) : Set ℂ := ball ((c-1:ℝ):ℂ) (1/8)

def guardedSwitchRight (c : ℝ) : Set ℂ := ball ((c+1:ℝ):ℂ) (1/8)

def guardedSwitchActive (c : ℝ) : Set ℂ := ball (c:ℂ) (1/8)

def guardedSwitchOuter (c : ℝ) : Set ℂ := ball (c:ℂ) 8

def guardedSwitchEmpty (c : ℝ) : Set ℂ :=
  guardedSwitchOuter c \ (guardedSwitchLeft c ∪ guardedSwitchRight c ∪ guardedSwitchActive c)

def guardedSwitchWindows (c : ℝ) : Fin 4 → Set ℂ :=
  ![guardedSwitchLeft c,guardedSwitchRight c,guardedSwitchEmpty c,guardedSwitchActive c]

theorem measurableSet_guardedSwitchWindows (c : ℝ) (i : Fin 4) :
    MeasurableSet (guardedSwitchWindows c i) := by
  fin_cases i
  · exact measurableSet_ball
  · exact measurableSet_ball
  · exact measurableSet_ball.diff ((measurableSet_ball.union measurableSet_ball).union measurableSet_ball)
  · exact measurableSet_ball

theorem guardedSwitchLeft_subset_outer (c : ℝ) : guardedSwitchLeft c ⊆ guardedSwitchOuter c := by
  apply ball_subset_ball'
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c-1-c = -1 by ring]
  norm_num

theorem guardedSwitchRight_subset_outer (c : ℝ) : guardedSwitchRight c ⊆ guardedSwitchOuter c := by
  apply ball_subset_ball'
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c+1-c = 1 by ring]
  norm_num

theorem guardedSwitchWindows_subset_outer (c : ℝ) (i : Fin 4) :
    guardedSwitchWindows c i ⊆ guardedSwitchOuter c := by
  fin_cases i
  · exact guardedSwitchLeft_subset_outer c
  · exact guardedSwitchRight_subset_outer c
  · exact sdiff_subset
  · exact ball_subset_ball (by norm_num)

theorem isBounded_guardedSwitchWindows (c : ℝ) (i : Fin 4) :
    Bornology.IsBounded (guardedSwitchWindows c i) :=
  isBounded_ball.subset (guardedSwitchWindows_subset_outer c i)

theorem disjoint_guardedSwitchLeft_right (c : ℝ) :
    Disjoint (guardedSwitchLeft c) (guardedSwitchRight c) := by
  apply ball_disjoint_ball
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c-1-(c+1) = -2 by ring]
  norm_num

theorem disjoint_guardedSwitchLeft_active (c : ℝ) :
    Disjoint (guardedSwitchLeft c) (guardedSwitchActive c) := by
  apply ball_disjoint_ball
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c-1-c = -1 by ring]
  norm_num

theorem disjoint_guardedSwitchRight_active (c : ℝ) :
    Disjoint (guardedSwitchRight c) (guardedSwitchActive c) := by
  apply ball_disjoint_ball
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show c+1-c = 1 by ring]
  norm_num

theorem pairwise_disjoint_guardedSwitchWindows (c : ℝ) :
    Pairwise (fun i j ↦ Disjoint (guardedSwitchWindows c i) (guardedSwitchWindows c j)) := by
  have h₀ : Disjoint (guardedSwitchLeft c) (guardedSwitchEmpty c) :=
    Set.disjoint_left.mpr (fun _ hz hw ↦ hw.2 (Or.inl (Or.inl hz)))
  have h₁ : Disjoint (guardedSwitchRight c) (guardedSwitchEmpty c) :=
    Set.disjoint_left.mpr (fun _ hz hw ↦ hw.2 (Or.inl (Or.inr hz)))
  have h₃ : Disjoint (guardedSwitchActive c) (guardedSwitchEmpty c) :=
    Set.disjoint_left.mpr (fun _ hz hw ↦ hw.2 (Or.inr hz))
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact h₀
    | exact h₀.symm
    | exact h₁
    | exact h₁.symm
    | exact h₃
    | exact h₃.symm
    | exact disjoint_guardedSwitchLeft_right c
    | exact (disjoint_guardedSwitchLeft_right c).symm
    | exact disjoint_guardedSwitchLeft_active c
    | exact (disjoint_guardedSwitchLeft_active c).symm
    | exact disjoint_guardedSwitchRight_active c
    | exact (disjoint_guardedSwitchRight_active c).symm

def guardedSwitchSmallCountLaw : Measure ℕ :=
  poissonMeasure ((volume (guardedSwitchActive 0)).toNNReal)

instance : IsProbabilityMeasure guardedSwitchSmallCountLaw :=
  inferInstanceAs (IsProbabilityMeasure (poissonMeasure _))

theorem poissonMeasure_volume_smallBall (z : ℂ) :
    poissonMeasure (volume (ball z (1/8))).toNNReal = guardedSwitchSmallCountLaw := by
  unfold guardedSwitchSmallCountLaw guardedSwitchActive
  congr 1
  apply NNReal.eq
  exact (volumeReal_complex_ball z (by norm_num)).trans
    (volumeReal_complex_ball (↑(0:ℝ)) (by norm_num)).symm

theorem guardedSwitchSmallCountLaw_real_singleton_pos (k : ℕ) :
    0 < guardedSwitchSmallCountLaw.real {k} := by
  apply poissonMeasure_real_singleton_pos
  rw [← NNReal.coe_pos,ENNReal.coe_toNNReal_eq_toReal]
  change 0 < volume.real (guardedSwitchActive 0)
  rw [guardedSwitchActive,volumeReal_complex_ball _ (by norm_num)]
  positivity

def guardedSwitchWindowCounts (c : ℝ) (p : State) : Fin 4 → ℕ :=
  fun i ↦ borelWindowCount (guardedSwitchWindows c i) p

theorem measurable_guardedSwitchWindowCounts (c : ℝ) :
    Measurable (guardedSwitchWindowCounts c) :=
  Measurable.of_eval fun i ↦ measurable_borelWindowCount (measurableSet_guardedSwitchWindows c i)

def guardedSwitchGuardPattern : Set (Fin 4 → ℕ) :=
  {k | k 0 = 1 ∧ k 1 = 1 ∧ k 2 = 0}

def guardedSwitchGuardEvent (c : ℝ) : Set State :=
  guardedSwitchWindowCounts c ⁻¹' guardedSwitchGuardPattern

theorem measurableSet_guardedSwitchGuardEvent (c : ℝ) : MeasurableSet (guardedSwitchGuardEvent c) :=
  MeasurableSet.of_discrete.preimage (measurable_guardedSwitchWindowCounts c)

def guardedSwitchScoreFromCounts (k : Fin 4 → ℕ) : ℝ :=
  guardedSwitchGuardPattern.indicator
    (fun u ↦ insertionScore guardedSwitchSmallCountLaw {0} {1} (u 3)) k

def guardedSwitchScore (c : ℝ) (p : State) : ℝ :=
  guardedSwitchScoreFromCounts (guardedSwitchWindowCounts c p)

theorem measurable_guardedSwitchScore (c : ℝ) : Measurable (guardedSwitchScore c) :=
  Measurable.of_discrete.comp (measurable_guardedSwitchWindowCounts c)

theorem abs_guardedSwitchScore_le_one (c : ℝ) (p : State) : |guardedSwitchScore c p| ≤ 1 := by
  unfold guardedSwitchScore guardedSwitchScoreFromCounts
  by_cases h : guardedSwitchWindowCounts c p ∈ guardedSwitchGuardPattern
  · rw [indicator_of_mem h]
    exact abs_insertionScore_le_one guardedSwitchSmallCountLaw _ _ _
  · rw [indicator_of_notMem h,abs_zero]
    exact zero_le_one

theorem real_guardedSwitchGuardEvent_and_active (c : ℝ) (A : Set ℕ) :
    law.real (guardedSwitchGuardEvent c ∩ {p | borelWindowCount (guardedSwitchActive c) p ∈ A}) =
      guardedSwitchSmallCountLaw.real {1}^2 *
        (poissonMeasure (volume (guardedSwitchEmpty c)).toNNReal).real {0} *
        guardedSwitchSmallCountLaw.real A := by
  let T : Fin 4 → Set ℕ := ![{1},{1},{0},A]
  have he : guardedSwitchGuardEvent c ∩ {p | borelWindowCount (guardedSwitchActive c) p ∈ A} =
      guardedSwitchWindowCounts c ⁻¹' univ.pi T := by
    ext p
    simp only [guardedSwitchGuardEvent,guardedSwitchGuardPattern,mem_inter_iff,mem_preimage,mem_ofPred_eq,
      mem_univ_pi,Fin.forall_fin_succ,Fin.isValue,Fin.succ_zero_eq_one,T,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.forall_fin_zero]
    change ((_ ∧ _ ∧ _) ∧ borelWindowCount (guardedSwitchActive c) p ∈ A) ↔
      (_ ∧ _ ∧ _ ∧ guardedSwitchWindowCounts c p 3 ∈ A ∧ True)
    simp only [guardedSwitchWindowCounts,guardedSwitchWindows,Matrix.cons_val_succ,Matrix.cons_val_zero,
      mem_singleton_iff,and_true]
    tauto
  rw [he,measureReal_def,← Measure.map_apply (measurable_guardedSwitchWindowCounts c)
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
  change ((borelWindowCountVectorLaw (guardedSwitchWindows c)) (univ.pi T)).toReal = _
  rw [borelWindowCountVectorLaw_eq_product (measurableSet_guardedSwitchWindows c)
    (isBounded_guardedSwitchWindows c) (fun i j hij ↦ by rw [(pairwise_disjoint_guardedSwitchWindows c hij).inter_eq,measure_empty])]
  unfold planarPoissonWindowCountVectorLaw
  rw [Measure.pi_pi,ENNReal.toReal_prod,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_two]
  change ((poissonMeasure (volume (guardedSwitchLeft c)).toNNReal).real {1}) *
    (((poissonMeasure (volume (guardedSwitchRight c)).toNNReal).real {1}) *
      (((poissonMeasure (volume (guardedSwitchEmpty c)).toNNReal).real {0}) *
        ((poissonMeasure (volume (guardedSwitchActive c)).toNNReal).real A))) = _
  rw [guardedSwitchLeft,guardedSwitchRight,guardedSwitchActive,poissonMeasure_volume_smallBall,
    poissonMeasure_volume_smallBall,poissonMeasure_volume_smallBall]
  ring

theorem real_guardedSwitchGuardEvent (c : ℝ) :
    law.real (guardedSwitchGuardEvent c) = guardedSwitchSmallCountLaw.real {1}^2 *
      (poissonMeasure (volume (guardedSwitchEmpty c)).toNNReal).real {0} := by
  simpa only [mem_univ,Set.ofPred_true,inter_univ,probReal_univ,mul_one] using
    real_guardedSwitchGuardEvent_and_active c univ

theorem guardedSwitchGuardEvent_real_lower (c : ℝ) :
    guardedSwitchSmallCountLaw.real {1}^2 * Real.exp (-(Real.pi*8^2)) ≤
      law.real (guardedSwitchGuardEvent c) := by
  rw [real_guardedSwitchGuardEvent,poissonMeasure_real_singleton]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  gcongr
  change volume.real (guardedSwitchEmpty c) ≤ Real.pi*8^2
  rw [← volumeReal_complex_ball (c:ℂ) (by norm_num : 0 ≤ (8:ℝ))]
  exact measureReal_mono (guardedSwitchWindows_subset_outer c 2)

theorem integral_guardedSwitchScore_eq_zero (c : ℝ) :
    (∫ p, guardedSwitchScore c p ∂law) = 0 := by
  classical
  let E (k : ℕ) := guardedSwitchGuardEvent c ∩ {p | borelWindowCount (guardedSwitchActive c) p ∈ ({k}:Set ℕ)}
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_guardedSwitchGuardEvent c).inter
      ((measurableSet_singleton k).preimage (measurable_borelWindowCount measurableSet_ball))
  have he : guardedSwitchScore c =
      fun p ↦ (E 1).indicator (fun _ ↦ guardedSwitchSmallCountLaw.real {0}) p -
        (E 0).indicator (fun _ ↦ guardedSwitchSmallCountLaw.real {1}) p := by
    funext p
    by_cases h : p ∈ guardedSwitchGuardEvent c
    · have hm : guardedSwitchWindowCounts c p ∈ guardedSwitchGuardPattern := h
      rw [guardedSwitchScore,guardedSwitchScoreFromCounts,indicator_of_mem hm,insertionScore]
      have hI (k : ℕ) : p ∈ E k ↔ guardedSwitchWindowCounts c p 3 ∈ ({k}:Set ℕ) :=
        and_iff_right h
      simp only [Set.indicator,hI]
    · have hm : guardedSwitchWindowCounts c p ∉ guardedSwitchGuardPattern := h
      rw [guardedSwitchScore,guardedSwitchScoreFromCounts,indicator_of_notMem hm]
      have hn k : p ∉ E k := fun hP ↦ h hP.1
      rw [indicator_of_notMem (hn 0),indicator_of_notMem (hn 1),sub_zero]
  rw [he,integral_sub ((integrable_const _).indicator (hE 1)) ((integrable_const _).indicator (hE 0)),
    integral_indicator (hE 1),integral_indicator (hE 0),setIntegral_const,setIntegral_const]
  simp only [E,real_guardedSwitchGuardEvent_and_active,smul_eq_mul]
  ring

end NHBandPoisson.PlanarPoissonSample
