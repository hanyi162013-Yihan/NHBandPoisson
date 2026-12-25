module

public import NHBandPoisson.PoissonNearCut
public import Mathlib.Probability.Independence.Basic

/-! Section 7.3, Step 7. The expected number of ordered close pairs
on distinct paths is bounded by the corresponding expectation against
an independent copy of the entire cut spectrum. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem indepFun_unfoldedRingLeafEigenvalues {W L : ℕ} (P : OpenPathPartition L) (t : ℝ) (z : ℂ)
    {i j : P.LeafEigenvalue W} (hij : i.1≠j.1) :
    IndepFun (fun A ↦ P.unfoldedRingLeafEigenvalues t z A i)
      (fun A ↦ P.unfoldedRingLeafEigenvalues t z A j) (matrixLaw W L) := by
  let T (l : P.Leaf) (A : BandMatrix W L) := P.leafMatrix (cutPeriodicWrap A) l
  have hT (l : P.Leaf) : MeasurePreserving (T l) (matrixLaw W L) (openMatrixLaw W (P.leafLength l)) :=
    (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) l).comp
      (P.measurePreserving_ringLeafMatrix W)
  have hI : iIndepFun T (matrixLaw W L) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun l ↦ (hT l).measurable.aemeasurable)).mpr
    simp_rw [fun l ↦ (hT l).map_eq]
    exact (P.measurePreserving_ringLeafMatrix W).map_eq
  have hm (i : P.LeafEigenvalue W) : Measurable (fun A : BandMatrix W (P.leafLength i.1) ↦
      (t:ℂ)*(orderedEigenvalues A i.2-z)) :=
    ((measurable_orderedEigenvalues.eval (a:=i.2)).sub_const z).const_mul _
  exact (hI.indepFun hij).comp (hm i) (hm j)

def poissonClosePair (R d : ℝ) : ℂ × ℂ→ℝ≥0∞ :=
  {p : ℂ × ℂ | ‖p.1‖<R ∧ dist p.2 p.1<d}.indicator (fun _ ↦ 1)

theorem measurable_poissonClosePair (R d : ℝ) : Measurable (poissonClosePair R d) := by
  unfold poissonClosePair
  exact measurable_const.indicator ((measurableSet_lt measurable_fst.norm measurable_const).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I]

def poissonCrossLoss (tag : I→J) (Y : I→ℂ) (R d : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑ i,∑ j,if tag i≠tag j then poissonClosePair R d (Y i,Y j) else 0

theorem measurable_poissonCrossLoss (tag : I→J) {Y : Ω→I→ℂ} (hY : Measurable Y) (R d : ℝ) :
    Measurable (fun A ↦ poissonCrossLoss tag (Y A) R d) := by
  classical
  unfold poissonCrossLoss
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  by_cases h : tag i≠tag j
  · simp only [ite_eq_left h]
    exact (measurable_poissonClosePair R d).comp ((hY.eval (a:=i)).prodMk (hY.eval (a:=j)))
  · simp only [ite_eq_right h]; exact measurable_const

theorem lintegral_poissonClosePair_of_indep {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω→ℂ} (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g μ) (R d : ℝ) :
    (∫⁻ A,poissonClosePair R d (f A,g A) ∂μ)=
      ∫⁻ A,∫⁻ B,poissonClosePair R d (f A,g B) ∂μ ∂μ := by
  have hF := measurable_poissonClosePair R d
  have hfg : Measurable (Prod.map f g) := (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hh : Measurable (fun p : Ω × Ω ↦ poissonClosePair R d (Prod.map f g p)) := hF.comp hfg
  rw [← lintegral_map hF (hf.prodMk hg),hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_prod_map μ μ hf hg,lintegral_map hF hfg,
    lintegral_prod _ hh.aemeasurable]
  rfl

theorem poissonClosePair_sum (R d : ℝ) (x : ℂ) (Y : I→ℂ) :
    ∑ j,poissonClosePair R d (x,Y j)=
      if ‖x‖<R then ENNReal.ofReal (configurationDiskCount Y x d) else 0 := by
  classical
  by_cases h : ‖x‖<R
  · rw [ite_eq_left h,configurationDiskCount_eq_finitePointWindowCount,ENNReal.ofReal_natCast]
    simp only [poissonClosePair,indicator_apply,mem_ofPred_eq,h,true_and,
      finitePointWindowCount,Finset.card_filter,mem_ball,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  · simp [poissonClosePair,h]

set_option maxHeartbeats 1200000 in
theorem lintegral_poissonCrossLoss_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (tag : I→J) {Y : Ω→I→ℂ} (hY : Measurable Y)
    (hi : ∀ i j,tag i≠tag j → IndepFun (fun A ↦ Y A i) (fun A ↦ Y A j) μ)
    {R d M m : ℝ}
    (hBig : (∫ A,configurationDiskCount (Y A) 0 R ∂μ)≤M)
    (hSmall : ∀ x : ℂ,‖x‖<R → (∫ B,configurationDiskCount (Y B) x d ∂μ)≤m) :
    (∫⁻ A,poissonCrossLoss tag (Y A) R d ∂μ)≤ENNReal.ofReal M*ENNReal.ofReal m := by
  classical
  let F := poissonClosePair R d
  have hF := measurable_poissonClosePair R d
  let G (i j : I) A := if tag i≠tag j then F (Y A i,Y A j) else 0
  have hG (i j : I) : Measurable (G i j) := by
    unfold G
    split_ifs
    · exact hF.comp ((hY.eval (a:=i)).prodMk (hY.eval (a:=j)))
    · exact measurable_const
  let H (i : I) (A : Ω) := if ‖Y A i‖<R then ENNReal.ofReal m else 0
  have hH (i : I) : Measurable (H i) :=
    Measurable.ite (measurableSet_lt (hY.eval (a:=i)).norm measurable_const) measurable_const measurable_const
  have hcopy (i j : I) : (∫⁻ A,G i j A ∂μ)≤∫⁻ A,∫⁻ B,F (Y A i,Y B j) ∂μ ∂μ := by
    by_cases hij : tag i≠tag j
    · simp only [G,ite_eq_left hij]
      exact (lintegral_poissonClosePair_of_indep (hY.eval (a:=i)) (hY.eval (a:=j)) (hi i j hij) R d).le
    · simp only [G,ite_eq_right hij,lintegral_zero]; exact bot_le
  have hsum (i : I) : (∫⁻ A,∑ j,G i j A ∂μ)≤∫⁻ A,H i A ∂μ := by
    rw [lintegral_finsetSum _ fun j _ ↦ hG i j]
    refine (Finset.sum_le_sum fun j _ ↦ hcopy i j).trans ?_
    have hm (j : I) : Measurable (fun A ↦ ∫⁻ B,F (Y A i,Y B j) ∂μ) :=
      (show Measurable (Function.uncurry (fun A B ↦ F (Y A i,Y B j))) from
        hF.comp (((hY.eval (a:=i)).comp measurable_fst).prodMk
          ((hY.eval (a:=j)).comp measurable_snd))).lintegral_prod_right
    rw [← lintegral_finsetSum _ fun j _ ↦ hm j]
    refine lintegral_mono fun A ↦ ?_
    have hm' (j : I) : Measurable (fun B ↦ F (Y A i,Y B j)) :=
      hF.comp (measurable_const.prodMk (hY.eval (a:=j)))
    rw [← lintegral_finsetSum _ fun j _ ↦ hm' j]
    unfold F H
    simp_rw [poissonClosePair_sum]
    split_ifs with hh
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_configurationDiskCount μ hY _ _)
        (ae_of_all _ fun _ ↦ configurationDiskCount_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (hSmall _ hh)
    · simp
  change (∫⁻ A,∑ i,∑ j,G i j A ∂μ)≤_
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ hG i j]
  refine (Finset.sum_le_sum fun i _ ↦ hsum i).trans ?_
  rw [← lintegral_finsetSum _ fun i _ ↦ hH i]
  have he (A : Ω) : ∑ i,H i A=ENNReal.ofReal (configurationDiskCount (Y A) 0 R)*ENNReal.ofReal m := by
    rw [configurationDiskCount_eq_finitePointWindowCount,ENNReal.ofReal_natCast]
    simp only [H,finitePointWindowCount,Finset.card_filter,mem_ball,dist_zero_right,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  simp_rw [he]
  have hmeas : Measurable (fun A ↦ ENNReal.ofReal (configurationDiskCount (Y A) 0 R)) :=
    ENNReal.measurable_ofReal.comp (measurable_configurationDiskCount Y hY 0 R)
  rw [lintegral_mul_const _ hmeas,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_configurationDiskCount μ hY _ _)
      (ae_of_all _ fun _ ↦ configurationDiskCount_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hBig) bot_le

end NHBandPoisson
