module

public import NHBandPoisson.PoissonGuardedSwitchCovariance
public import NHBandPoisson.VarianceIndependentScores

/-! Independent guarded insertions occur at positive density. Each
has a uniformly positive covariance with the total switch count,
which gives a strictly positive asymptotic variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem indepFun_guardedSwitchScore_of_separated {c d : ℝ} (h : 16 ≤ |c-d|) :
    IndepFun (guardedSwitchScore c) (guardedSwitchScore d) law := by
  let b : Fin 2 → ℝ := ![c,d]
  let D (i : Fin 2 × Fin 4) := guardedSwitchWindows (b i.1) i.2
  have hD i : MeasurableSet (D i) := measurableSet_guardedSwitchWindows _ _
  have hDb i : Bornology.IsBounded (D i) := isBounded_guardedSwitchWindows _ _
  have hOuter : Pairwise (fun i j ↦ Disjoint (guardedSwitchOuter (b i)) (guardedSwitchOuter (b j))) := by
    have hCD : Disjoint (guardedSwitchOuter c) (guardedSwitchOuter d) := by
      apply ball_disjoint_ball
      rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq]
      linarith only [h]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hCD
    · exact hCD.symm
    · exact (hij rfl).elim
  have hArea (i j : Fin 2 × Fin 4) (hij : i ≠ j) : volume (D i ∩ D j) = 0 := by
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    by_cases he : i = j
    · subst j
      have hk : k ≠ l := fun h ↦ hij (congrArg (Prod.mk i) h)
      rw [(pairwise_disjoint_guardedSwitchWindows (b i) hk).inter_eq,measure_empty]
    · have hb := (hOuter he).mono (guardedSwitchWindows_subset_outer (b i) k)
        (guardedSwitchWindows_subset_outer (b j) l)
      exact hb.inter_eq ▸ measure_empty
  have hI := iIndepFun_borelWindowCount_of_disjoint hD hDb hArea
  let S : Set (Fin 2 × Fin 4) := {i | i.1 = 0}
  let T : Set (Fin 2 × Fin 4) := {i | i.1 = 1}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun i hi hj ↦
    (by decide : (0:Fin 2) ≠ 1) ((show i.1 = 0 from hi).symm.trans hj)
  let f (u : S → ℕ) := guardedSwitchScoreFromCounts (fun i ↦ u ⟨(0,i),rfl⟩)
  let g (u : T → ℕ) := guardedSwitchScoreFromCounts (fun i ↦ u ⟨(1,i),rfl⟩)
  exact (hI.indepFun_set S T hST (fun i ↦ measurable_borelWindowCount (hD i))).comp
    (Measurable.of_discrete : Measurable f) (Measurable.of_discrete : Measurable g)

def guardedSwitchScoreCovarianceLower : ℝ :=
  guardedSwitchSmallCountLaw.real {0} * guardedSwitchSmallCountLaw.real {1} *
    (guardedSwitchSmallCountLaw.real {1}^2 * Real.exp (-(Real.pi*8^2)))

theorem guardedSwitchScoreCovarianceLower_pos : 0 < guardedSwitchScoreCovarianceLower := by
  unfold guardedSwitchScoreCovarianceLower
  exact mul_pos (mul_pos (guardedSwitchSmallCountLaw_real_singleton_pos 0)
    (guardedSwitchSmallCountLaw_real_singleton_pos 1))
    (mul_pos (pow_pos (guardedSwitchSmallCountLaw_real_singleton_pos 1) _) (Real.exp_pos _))

theorem variance_poissonLineSwitchCountReal_twenty_mul_ge (m : ℕ) :
    (m:ℝ)*guardedSwitchScoreCovarianceLower^2 ≤
      Var[poissonLineSwitchCountReal ((20*m:ℕ):ℝ);law] := by
  let c (i : Fin m) : ℝ := 4+20*(i.val:ℝ)
  have hC i : 2 < c i := by
    dsimp [c]
    linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have hM (i : Fin m) : c i+2 < ((20*m:ℕ):ℝ) := by
    have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    dsimp [c]
    push_cast
    linarith
  have hInd : Pairwise (fun i j ↦ IndepFun (guardedSwitchScore (c i)) (guardedSwitchScore (c j)) law) := by
    intro i j hij
    apply indepFun_guardedSwitchScore_of_separated
    have h : i.val ≠ j.val := fun he ↦ hij (Fin.ext he)
    rcases lt_or_gt_of_ne h with hLt | hLt
    · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hLt
      dsimp [c]
      have hNeg : (4+20*(i.val:ℝ))-(4+20*(j.val:ℝ)) ≤ 0 := by linarith
      rw [abs_of_nonpos hNeg]
      linarith
    · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hLt
      dsimp [c]
      have hPos : 0 ≤ (4+20*(i.val:ℝ))-(4+20*(j.val:ℝ)) := by linarith
      rw [abs_of_nonneg hPos]
      linarith
  have hCov (i : Fin m) : guardedSwitchScoreCovarianceLower ≤
      cov[poissonLineSwitchCountReal ((20*m:ℕ):ℝ),guardedSwitchScore (c i);law] := by
    rw [covariance_poissonLineSwitchCountReal_guardedSwitchScore (20*m) (hC i) (hM i)]
    exact mul_le_mul_of_nonneg_left (guardedSwitchGuardEvent_real_lower (c i))
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
  simpa only [Finset.card_univ,Fintype.card_fin] using
    variance_ge_card_mul_sq_of_independent_scores (memLp_poissonLineSwitchCountReal_nat (20*m))
      (Finset.univ : Finset (Fin m)) (fun i ↦ guardedSwitchScore (c i))
      (fun i _ ↦ measurable_guardedSwitchScore (c i))
      (fun i _ ↦ ae_of_all _ (abs_guardedSwitchScore_le_one (c i)))
      (fun _ _ _ _ h ↦ hInd h) guardedSwitchScoreCovarianceLower_pos (fun i _ ↦ hCov i)

theorem poissonSwitchVarianceRate_ge_guardedScore :
    guardedSwitchScoreCovarianceLower^2/20 ≤ poissonSwitchVarianceRate := by
  have hMul : Tendsto (fun m : ℕ ↦ (20:ℝ)*(m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  have hLim := tendsto_poissonLineSwitchCountReal_varianceRate.comp hMul
  apply ge_of_tendsto hLim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have h₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hV := variance_poissonLineSwitchCountReal_twenty_mul_ge m
  rw [Nat.cast_mul,Nat.cast_ofNat] at hV
  change guardedSwitchScoreCovarianceLower^2/20 ≤
    Var[poissonLineSwitchCountReal (20*(m:ℝ));law]/(20*(m:ℝ))
  apply (le_div_iff₀ (mul_pos (by norm_num) h₀)).mpr
  convert hV using 1
  ring

theorem poissonSwitchVarianceRate_pos : 0 < poissonSwitchVarianceRate :=
  (div_pos (pow_pos guardedSwitchScoreCovarianceLower_pos _) (by norm_num)).trans_le
    poissonSwitchVarianceRate_ge_guardedScore

end NHBandPoisson.PlanarPoissonSample
