module

public import NHBandPoisson.CrossoverCyclicGaussianOpenPathApproximation
public import NHBandPoisson.CrossoverChannelIidOpenPathLimit
public import NHBandPoisson.StandardGaussianProductSupTail

/-! The normalized free cyclic Gaussian drivers are close on every
path to the same innovations scaled by the bulk variance. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def crossoverOpenGaussianScale (q : ℝ) : ℝ := (Real.sqrt (2*(1-q)/3))⁻¹

theorem continuousAt_crossoverOpenGaussianScale {q : ℝ} (hq : q<1) :
    ContinuousAt crossoverOpenGaussianScale q := by
  apply ContinuousAt.inv₀
  · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun x : ℝ ↦ 2*(1-x)/3))).continuousAt
  · exact (Real.sqrt_pos.mpr (by linarith only [hq] : 0 < (2*(1-q)/3:ℝ))).ne'

def crossoverChannelFilteredOpenGrid {I : Type*} {r : ℕ} (l : ℕ) (q : ℝ) (t : Fin (r+1) → unitInterval)
    (x : Fin (l+1) × I → ℝ) : Fin (r+1) → I → ℝ :=
  let L := l+1
  fun j a ↦ crossoverIidGaussianOpenPathSample l
    (crossoverFilteredInnovation (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L)
      (fun i ↦ x (i,a))) (t j)

theorem measurable_crossoverChannelFilteredOpenGrid {I : Type*} {r : ℕ}
    (l : ℕ) (q : ℝ) (t : Fin (r+1) → unitInterval) :
    Measurable (crossoverChannelFilteredOpenGrid (I := I) l q t) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro a
  apply (continuous_eval_const (t j)).measurable.comp
  apply (continuous_crossoverIidGaussianOpenPathSample l).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Fin (l+1) × I → ℝ ↦
    crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) (crossoverScalarARWeight q (l+1))
      (fun k ↦ x (k,a)) i)
  unfold crossoverFilteredInnovation
  fun_prop

def crossoverChannelFilteredOpenPath {I : Type*} (l : ℕ) (q : ℝ)
    (x : Fin (l+1) × I → ℝ) : I → C(unitInterval,ℝ) :=
  fun a ↦ crossoverIidGaussianOpenPathSample l
    (crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) (crossoverScalarARWeight q (l+1))
      (fun i ↦ x (i,a)))

theorem measurable_crossoverChannelFilteredOpenPath {I : Type*} (l : ℕ) (q : ℝ) :
    Measurable (crossoverChannelFilteredOpenPath (I := I) l q) := by
  apply measurable_pi_iff.mpr
  intro a
  apply (continuous_crossoverIidGaussianOpenPathSample l).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Fin (l+1) × I → ℝ ↦
    crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1)) (crossoverScalarARWeight q (l+1))
      (fun k ↦ x (k,a)) i)
  unfold crossoverFilteredInnovation
  fun_prop

set_option maxHeartbeats 8800000 in
theorem tendsto_measureReal_crossoverChannelFilteredOpenPath_error (I : Type*) [Fintype I]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (q : ℕ → ℝ)
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (crossoverChannelGaussianProbability I (l n+1) : Measure (Fin (l n+1) × I → ℝ)).real
      {x | ε < dist (crossoverChannelFilteredOpenPath (l n) (q n) x)
        (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenPath (l n) x)}) atTop (𝓝 0) := by
  let L n := l n+1
  let ν n := (crossoverChannelGaussianProbability I (L n) : Measure (Fin (L n) × I → ℝ))
  let C : ℝ := 24/δ^2
  have hC : 0<C := by dsimp [C]; positivity
  let a := ε/C
  have ha : 0<a := div_pos hε hC
  let M := (Fintype.card I : ℝ)*3/a^4
  have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have hU := (tendsto_inv_atTop_zero.comp hL).const_mul M
  rw [mul_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hBulk, hl.eventually_ge_atTop 1] with n hB hn
  let S (b : I) := {x : Fin (L n) × I → ℝ | a * Real.sqrt (L n) < ‖fun i : Fin (L n) ↦ x (i,b)‖}
  have hS (b : I) : (ν n).real (S b) ≤ 3*(L n:ℝ)/(a*Real.sqrt (L n))^4 := by
    let T : Set (Fin (L n) → ℝ) := {u | a * Real.sqrt (L n) < ‖u‖}
    have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_norm.measurable
    have hMP := measurePreserving_crossoverInnovationChannel_eval (L n) b
    have he : (ν n) (S b) = (crossoverGaussianBlockLaw (L n)) T :=
      hMP.measure_preimage hT.nullMeasurableSet
    change ((ν n) (S b)).toReal ≤ _
    rw [he]
    exact measureReal_standardGaussianProduct_norm_gt_le _ (mul_pos ha (Real.sqrt_pos.mpr (by positivity)))
  have hκ := crossoverScalarAR_coefficients hB.1 hδ hδ' hB.2
  have hρ : |crossoverScalarARParameter (q n)|<1 := hκ.2.1.trans_lt (by linarith)
  have hScale : (Real.sqrt (crossoverScalarARScale (q n)))⁻¹/(1-crossoverScalarARParameter (q n)) =
      crossoverOpenGaussianScale (q n) :=
    ringCyclicGaussianVarianceScale_eq ((by norm_num : (0:ℝ)<1/9).trans_le hκ.1) hρ
      (by linarith only [hκ.2.2.1]) (by linarith only [hκ.2.2.2])
  have hSub : {x : Fin (L n) × I → ℝ | ε < dist (crossoverChannelFilteredOpenPath (l n) (q n) x)
        (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenPath (l n) x)} ⊆ ⋃ b, S b := by
    intro x hx
    change ε < dist (crossoverChannelFilteredOpenPath (l n) (q n) x)
        (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenPath (l n) x) at hx
    by_contra h
    apply not_le_of_gt hx
    apply (dist_pi_le_iff hε.le).mpr
    intro b
    let u : Fin (L n) → ℝ := fun i ↦ x (i,b)
    have hu : ‖u‖ ≤ a * Real.sqrt (L n) :=
      le_of_not_gt (fun hb ↦ h (mem_iUnion.mpr ⟨b, hb⟩))
    have hPath := norm_crossoverCyclicGaussianOpenPathSample_sub_le hδ hκ.1 hκ.2.1 (l n) u
    rw [hScale, ← crossoverIidGaussianOpenPathSample_filter_eq hB.1 hδ hδ' hB.2 hn] at hPath
    rw [dist_eq_norm]
    change ‖(crossoverIidGaussianOpenPathSample (l n)
      (crossoverFilteredInnovation (finRotate (L n)).symm (Finset.range (L n)) (crossoverScalarARWeight (q n) (L n)) u) -
      crossoverOpenGaussianScale (q n) • crossoverIidGaussianOpenPathSample (l n) u)‖ ≤ _
    refine hPath.trans ?_
    change C*(‖u‖/Real.sqrt (L n)) ≤ ε
    have hL₀ : 0 < Real.sqrt (L n) := Real.sqrt_pos.mpr (by positivity)
    calc
      _ ≤ C*a := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL₀).2 hu) hC.le
      _ = ε := mul_div_cancel₀ _ hC.ne'
  change (ν n).real _ ≤ M*(L n : ℝ)⁻¹
  calc
    _ ≤ (ν n).real (⋃ b, S b) := measureReal_mono hSub
    _ ≤ ∑ b, (ν n).real (S b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : I, 3*(L n:ℝ)/(a*Real.sqrt (L n))^4 := Finset.sum_le_sum fun b _ ↦ hS b
    _ = _ := by
      have hL₀ : (L n : ℝ) ≠ 0 := by positivity
      have hs : (Real.sqrt (L n))^4 = (L n : ℝ)^2 := by
        rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, hs, M]
      field_simp

set_option maxHeartbeats 8800000 in
theorem tendsto_measureReal_crossoverChannelFilteredOpenGrid_error (I : Type*) [Fintype I]
    {r : ℕ} (t : Fin (r+1) → unitInterval) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (q : ℕ → ℝ)
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (crossoverChannelGaussianProbability I (l n+1) : Measure (Fin (l n+1) × I → ℝ)).real
      {x | ε < dist (crossoverChannelFilteredOpenGrid (l n) (q n) t x)
        (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenGrid (l n) t x)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_crossoverChannelFilteredOpenPath_error I l hl hδ hδ' q hBulk hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change ε < dist (crossoverChannelFilteredOpenGrid (l n) (q n) t x)
        (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenGrid (l n) t x) at hx
  by_contra h
  apply not_le_of_gt hx
  apply (dist_pi_le_iff hε.le).mpr
  intro j
  apply (dist_pi_le_iff hε.le).mpr
  intro a
  have hP : dist (crossoverChannelFilteredOpenPath (l n) (q n) x)
      (crossoverOpenGaussianScale (q n) • crossoverChannelIidOpenPath (l n) x) ≤ ε :=
    le_of_not_gt h
  have hA := (dist_pi_le_iff hε.le).mp hP a
  exact (ContinuousMap.dist_le hε.le).mp hA (t j)

end NHBandPoisson
