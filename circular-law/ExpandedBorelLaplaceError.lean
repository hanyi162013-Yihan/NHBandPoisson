module

public import ExpandedBorelLaplaceApprox

/-! A uniform bound on the first moment of every Borel window gives an
L¹ comparison for all Laplace functionals, regardless of test height.
The proof integrates the superlevel sets of the one-point error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson
namespace ExpandedBorelLaplace

private theorem tail_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) :
    IntegrableOn (fun t : ℝ ↦ μ.real {x | t < g x}) (Ioi 0) := by
  have hm : Antitone (fun t : ℝ ↦ μ {x | t < g x}) :=
    fun _ _ h ↦ measure_mono (fun _ hx ↦ lt_of_le_of_lt h hx)
  refine ⟨hm.measurable.ennreal_toReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)).mpr ?_⟩
  have h := hg.lintegral_lt_top
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hg₀) hg.aemeasurable] at h
  exact lt_of_le_of_lt (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le) h

theorem test_of_counts {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → J → ℂ} (hY : Measurable Y)
    {g : ℂ → ℝ} (hg : Measurable g) (hc : HasCompactSupport g)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1) {R ε : ℝ}
    (hs : tsupport g ⊆ closedBall 0 R)
    (h : ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y ω j) ∂μ) - volume.real U| ≤ ε*volume.real U) :
    |(∫ ω, ∑ j, g (Y ω j) ∂μ) - ∫ x, g x| ≤ ε * ∫ x, g x := by
  let A (j : J) (t : ℝ) := {ω | t < g (Y ω j)}
  let S (t : ℝ) := {x | t < g x}
  let F (t : ℝ) := ∑ j, μ.real (A j t)
  let G (t : ℝ) := volume.real (S t)
  have hm (j : J) : Measurable (fun ω ↦ g (Y ω j)) :=
    hg.comp ((measurable_pi_apply j).comp hY)
  have hi (j : J) : Integrable (fun ω ↦ g (Y ω j)) μ := by
    apply Integrable.of_bound (hm j).aestronglyMeasurable 1
    exact ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (hg₀ _)).trans_le (hg₁ _)
  have ht (j : J) : IntegrableOn (fun t ↦ μ.real (A j t)) (Ioi 0) :=
    tail_integrable (hi j) (fun _ ↦ hg₀ _)
  have hF : IntegrableOn F (Ioi 0) := integrable_finsetSum _ fun j _ ↦ ht j
  have hI : Integrable g := integrable_bounded hg hc hg₀ hg₁
  have hG : IntegrableOn G (Ioi 0) := tail_integrable hI hg₀
  have he : (∫ ω, ∑ j, g (Y ω j) ∂μ) = ∫ t in Ioi 0, F t := by
    unfold F
    rw [integral_finsetSum _ fun j _ ↦ hi j,integral_finsetSum _ fun j _ ↦ ht j]
    exact Finset.sum_congr rfl fun j _ ↦ (hi j).integral_eq_integral_meas_lt
      (ae_of_all _ fun _ ↦ hg₀ _)
  have he' : (∫ x, g x) = ∫ t in Ioi 0, G t :=
    hI.integral_eq_integral_meas_lt (ae_of_all _ hg₀)
  rw [he,he',← integral_sub hF hG,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hG.const_mul ε) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hS : MeasurableSet (S t) := measurableSet_lt measurable_const hg
  have hSub : S t ⊆ closedBall 0 R := by
    intro x hx
    exact hs (subset_tsupport _ (Function.mem_support.mpr (ne_of_gt (lt_trans ht' hx))))
  have heq : (∫ ω, ∑ j, (S t).indicator (1:ℂ → ℝ) (Y ω j) ∂μ) = F t := by
    have hA (j : J) : MeasurableSet (A j t) := measurableSet_lt measurable_const (hm j)
    have ha (j : J) (ω : Ω) :
        (S t).indicator (1:ℂ → ℝ) (Y ω j) = (A j t).indicator (1:Ω → ℝ) ω := by
      by_cases hx : t < g (Y ω j)
      · simp only [indicator_of_mem (show Y ω j ∈ S t from hx),
          indicator_of_mem (show ω ∈ A j t from hx),Pi.one_apply]
      · exact (indicator_of_notMem (show Y ω j ∉ S t from hx) _).trans
          (indicator_of_notMem (show ω ∉ A j t from hx) _).symm
    simp_rw [ha]
    have ha' (j : J) : Integrable ((A j t).indicator (1:Ω → ℝ)) μ :=
      (integrable_const (1:ℝ)).indicator (hA j)
    rw [integral_finsetSum _ (fun j _ ↦ ha' j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hA j)
  have hh := h _ hS hSub
  rw [heq] at hh
  exact (Real.norm_eq_abs _).trans_le hh

private theorem abs_prod_sub_prod_le_sum_abs {J : Type*} (s : Finset J) (p q : J → ℝ)
    (hp : ∀ i∈s, 0≤p i ∧ p i≤1) (hq : ∀ i∈s, 0≤q i ∧ q i≤1) :
    |(∏ i∈s, p i)-(∏ i∈s, q i)|≤∑ i∈s, |p i-q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hpi := hp i (Finset.mem_insert_self _ _)
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hp' j hj := hp j (Finset.mem_insert_of_mem hj)
    have hq' j hj := hq j (Finset.mem_insert_of_mem hj)
    let P := ∏ j∈s, p j
    let Q := ∏ j∈s, q j
    have hP₀ : 0≤P := Finset.prod_nonneg (fun j hj ↦ (hp' j hj).1)
    have hP₁ : P≤1 := by
      calc
        _ ≤ ∏ _ ∈ s, (1:ℝ) := Finset.prod_le_prod₀ (fun j hj ↦ (hp' j hj).1) (fun j hj ↦ (hp' j hj).2)
        _ = _ := by simp
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    change |p i*P-q i*Q|≤_
    rw [show p i*P-q i*Q=(p i-q i)*P+q i*(P-Q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hP₀,abs_of_nonneg hqi.1]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hP₁ (abs_nonneg _)).trans_eq (mul_one _))
      ((mul_le_mul hqi.2 (ih hp' hq') (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

variable {f g : ℂ → ℝ}

/-- The Poisson limit changes by at most the L¹ error of its Laplace factors. -/
theorem unit_error (hf : Measurable f) (hg : Measurable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    dist (unitPlanarPoissonLaplace f) (unitPlanarPoissonLaplace g) ≤
      ∫ x, discrepancy f g x := by
  let T (v : ℂ → ℝ) (x : ℂ) := 1 - Real.exp (-v x)
  have ht {v : ℂ → ℝ} (hv : ∀ x, 0 ≤ v x) (x : ℂ) : 0 ≤ T v x :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv x)))
  have hi {v : ℂ → ℝ} (hv : Measurable v) (hc : HasCompactSupport v) (h₀ : ∀ x, 0 ≤ v x) :
      Integrable (T v) :=
    integrable_bounded (measurable_const.sub hv.neg.exp)
      (hc.comp_left (g:=fun t ↦ 1 - Real.exp (-t)) (by simp)) (ht h₀)
      (fun _ ↦ sub_le_self _ (Real.exp_nonneg _))
  rw [Real.dist_eq]
  refine (abs_exp_neg_sub_exp_neg_le (integral_nonneg (ht hf₀)) (integral_nonneg (ht hg₀))).trans ?_
  rw [← integral_sub (hi hf hfc hf₀) (hi hg hgc hg₀)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change |1 - Real.exp (-f x) - (1 - Real.exp (-g x))| = discrepancy f g x
  rw [sub_sub_sub_cancel_left,discrepancy,abs_sub_comm]

/-- The analogous comparison for an arbitrary finite configuration.
A factor of two suffices once the intensity of each window is at most
twice its area. -/
theorem integral_error {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → J → ℂ} (hY : Measurable Y)
    (hf : Measurable f) (hg : Measurable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) {R : ℝ}
    (hs : tsupport (discrepancy f g) ⊆ closedBall 0 R)
    (h : ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y ω j) ∂μ) - volume.real U| ≤ 1 * volume.real U) :
    dist (∫ ω, Real.exp (-(∑ j, f (Y ω j))) ∂μ)
      (∫ ω, Real.exp (-(∑ j, g (Y ω j))) ∂μ) ≤ 2 * ∫ x, discrepancy f g x := by
  have hd := discrepancy_measurable hf hg
  have hd' := discrepancy_le_one hf₀ hg₀
  have hD : Integrable (fun ω ↦ ∑ j, discrepancy f g (Y ω j)) μ := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    apply Integrable.of_bound (hd.comp ((measurable_pi_apply j).comp hY)).aestronglyMeasurable 1
    exact ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hd' _)
  have hc := test_of_counts μ hY hd (discrepancy_compact hfc hgc) (fun _ ↦ abs_nonneg _) hd' hs h
  rw [Real.dist_eq,← integral_sub (integrable_configurationLaplace μ hY hf hf₀)
    (integrable_configurationLaplace μ hY hg hg₀),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hD ?_).trans (by linarith only [(abs_le.mp hc).2])
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,Real.exp_sum,Real.exp_sum]
  exact abs_prod_sub_prod_le_sum_abs _ _ _
    (fun j _ ↦ ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ _))⟩)
    (fun j _ ↦ ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg₀ _))⟩)

end ExpandedBorelLaplace
end NHBandPoisson
