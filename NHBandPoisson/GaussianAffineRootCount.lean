module

public import NHBandPoisson.AffineHolomorphicRootArea
public import NHBandPoisson.MeasurableRegularRootCount
public import NHBandPoisson.GaussianAffineRootWeight
public import NHBandPoisson.OpenKernelRegressionScale
public import NHBandPoisson.GaussianRowScale

/-! Kac–Rice for simple roots of an affine Gaussian holomorphic function
with deterministic analytic coefficients. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem gaussianRowAction_insertPinnedRow_raw (a : J → ℂ) (i : J)
    (y : RowOffPin i → ℂ) (s : ℂ) :
    gaussianRowAction a (insertPinnedRow i (y,s)) = gaussianOffPinAction a i y + a i * s := by
  unfold gaussianRowAction
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hFilter : Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by ext j; simp
  rw [hFilter, ← Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j ↦ j ≠ i)]
  have hOff (j : RowOffPin i) : insertPinnedRow i (y,s) j.val = y j :=
    dite_eq_left j.property
  have hPin : insertPinnedRow i (y,s) i = s := dite_eq_right (not_not.mpr rfl)
  simp only [gaussianOffPinAction, hOff, hPin, Finset.subtype_univ]

/-- Simple roots in a disk where the additional analytic chart coefficient
is nonzero. -/
noncomputable def guardedAffineRootCount (a : ℂ → J → ℂ) (m g : ℂ → ℂ)
    (c u : ℂ) (r : ℝ) (x : J → ℂ) : ℝ≥0∞ :=
  ↑({z : ℂ | z ∈ ball u r ∧ g z ≠ 0 ∧ gaussianRowAction (a z) x + c * m z = 0 ∧
    gaussianRowAction (fun j ↦ deriv (fun w ↦ a w j) z) x + c * deriv m z ≠ 0} : Set ℂ).encard

/-- Simple roots in a disk at which the chosen Gaussian coordinate has a
nonzero coefficient. -/
noncomputable def gaussianAffineRegularRootCount (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (c u : ℂ) (r : ℝ) (i : J) (x : J → ℂ) : ℝ≥0∞ :=
  guardedAffineRootCount a m (fun z ↦ a z i) c u r x
omit [DecidableEq J] in
theorem deriv_affineGaussianValue (a : ℂ → J → ℂ) (m : ℂ → ℂ) (c : ℂ)
    (x : J → ℂ) (z : ℂ) (ha : ∀ j, AnalyticAt ℂ (fun w ↦ a w j) z)
    (hm : AnalyticAt ℂ m z) :
    deriv (fun w ↦ gaussianRowAction (a w) x + c*m w) z =
      gaussianRowAction (fun j ↦ deriv (fun w ↦ a w j) z) x + c*deriv m z := by
  have h : HasDerivAt
      (fun w ↦ gaussianRowAction (a w) x + c*m w)
      (gaussianRowAction (fun j ↦ deriv (fun w ↦ a w j) z) x + c*deriv m z) z := by
    unfold gaussianRowAction
    apply HasDerivAt.add _ (hm.differentiableAt.hasDerivAt.const_mul c)
    exact HasDerivAt.fun_sum (fun j _ ↦ (ha j).differentiableAt.hasDerivAt.mul_const (x j))
  exact h.deriv

private theorem continuous_deriv_of_entire {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) : Continuous (deriv f) :=
  continuousOn_univ.mp hf.deriv.continuousOn
omit [DecidableEq J] in
theorem measurable_guardedAffineRootCount_joint (a : ℂ → J → ℂ) (m g : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun z ↦ a z j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (hg : Continuous g) (u : ℂ) (r : ℝ) :
    Measurable (fun x : ℂ × (J → ℂ) ↦ guardedAffineRootCount a m g x.1 u r x.2) := by
  let F (p : (ℂ × (J → ℂ)) × ℂ) := gaussianRowAction (a p.2) p.1.2 + p.1.1 * m p.2
  let D (p : (ℂ × (J → ℂ)) × ℂ) :=
    gaussianRowAction (fun j ↦ deriv (fun w ↦ a w j) p.2) p.1.2 + p.1.1 * deriv m p.2
  let G (p : (ℂ × (J → ℂ)) × ℂ) := min (r - dist p.2 u) (min ‖g p.2‖ ‖D p‖)
  have ha₀ (j : J) : Continuous (fun z ↦ a z j) :=
    continuousOn_univ.mp (ha j).continuousOn
  have ha₁ (j : J) : Continuous (deriv (fun z ↦ a z j)) := continuous_deriv_of_entire (ha j)
  have hm₀ : Continuous m := continuousOn_univ.mp hm.continuousOn
  have hm₁ : Continuous (deriv m) := continuous_deriv_of_entire hm
  have hF : Continuous F := by
    unfold F gaussianRowAction
    apply Continuous.add _ (continuous_fst.fst.mul (hm₀.comp continuous_snd))
    exact continuous_finsetSum _ fun j _ ↦
      ((ha₀ j).comp continuous_snd).mul ((continuous_apply j).comp continuous_fst.snd)
  have hD : Continuous D := by
    unfold D gaussianRowAction
    apply Continuous.add _ (continuous_fst.fst.mul (hm₁.comp continuous_snd))
    exact continuous_finsetSum _ fun j _ ↦
      ((ha₁ j).comp continuous_snd).mul ((continuous_apply j).comp continuous_fst.snd)
  have hG : Continuous G :=
    (continuous_const.sub (continuous_snd.dist continuous_const)).min
      ((hg.comp continuous_snd).norm.min hD.norm)
  have hM := measurable_encard_of_continuous_equation (closedBall u r) (isCompact_closedBall u r) hF hG
  have hEq (x : ℂ × (J → ℂ)) :
      {z : ℂ | z ∈ closedBall u r ∧ F (x,z) = 0 ∧ 0 < G (x,z)} =
        {z : ℂ | z ∈ ball u r ∧ g z ≠ 0 ∧ gaussianRowAction (a z) x.2 + x.1 * m z = 0 ∧
          gaussianRowAction (fun j ↦ deriv (fun w ↦ a w j) z) x.2 + x.1 * deriv m z ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_closedBall, mem_ball, G, lt_min_iff, sub_pos, norm_pos_iff, F, D]
    constructor
    · rintro ⟨_,hFz,hz,ha0,hd0⟩
      exact ⟨hz,ha0,hFz,hd0⟩
    · rintro ⟨hz,ha0,hFz,hd0⟩
      exact ⟨hz.le,hFz,hz,ha0,hd0⟩
  have hCast : Measurable (fun n : ℕ∞ ↦ (n : ℝ≥0∞)) := Measurable.of_discrete
  have h := hCast.comp hM
  change Measurable (fun x ↦ (↑({z : ℂ | z ∈ closedBall u r ∧ F (x,z) = 0 ∧
    0 < G (x,z)} : Set ℂ).encard : ℝ≥0∞)) at h
  simp_rw [hEq] at h
  exact h

omit [DecidableEq J] in
theorem measurable_gaussianAffineRegularRootCount_joint (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun z ↦ a z j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (u : ℂ) (r : ℝ) (i : J) :
    Measurable (fun x : ℂ × (J → ℂ) ↦ gaussianAffineRegularRootCount a m x.1 u r i x.2) :=
  measurable_guardedAffineRootCount_joint a m (fun z ↦ a z i) ha hm
    (continuousOn_univ.mp (ha i).continuousOn) u r
omit [DecidableEq J] in
theorem measurable_gaussianAffineRegularRootCount (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun z ↦ a z j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (c u : ℂ) (r : ℝ) (i : J) :
    Measurable (gaussianAffineRegularRootCount a m c u r i) := by
  change Measurable ((fun x : ℂ × (J → ℂ) ↦ gaussianAffineRegularRootCount a m x.1 u r i x.2) ∘
    fun x : J → ℂ ↦ (c,x))
  exact (measurable_gaussianAffineRegularRootCount_joint a m ha hm u r i).comp
    (measurable_const.prodMk measurable_id)

private theorem lintegral_solved_affineRootWeight {σ : ℝ≥0} (hσ : 0 < σ)
    (a b : J → ℂ) (m n c : ℂ) (i : J) (hi : a i ≠ 0) :
    let a' : J → ℂ := fun j ↦ a j/a i
    let u : ℂ := -(c*m)/a i
    (∫⁻ y, circularGaussianDensity σ (u - gaussianOffPinAction a' i y) *
      ENNReal.ofReal (‖(gaussianRowAction b (solvedGaussianRow a' i u y) + c*n)/a i‖ ^ 2)
      ∂Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)) =
      gaussianAffineRootWeight σ a b m n c := by
  intro a' u
  let ν := Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)
  let H (x : J → ℂ) := ENNReal.ofReal (‖gaussianRowAction b x + c*n‖ ^ 2)
  let k := ENNReal.ofReal ((‖a i‖^2)⁻¹)
  let D (y : RowOffPin i → ℂ) := circularGaussianDensity σ (u-gaussianOffPinAction a' i y)
  have hu : a i * u = -(c*m) := by change a i * (-(c*m)/a i) = _; field_simp
  have hs : Measurable (solvedGaussianRow a' i u) :=
    ((continuous_solvedGaussianRow a' i).comp (continuous_const.prodMk continuous_id)).measurable
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp (((continuous_gaussianRowAction b).add continuous_const).norm.pow 2).measurable
  have hD : Measurable D :=
    (measurable_circularGaussianDensity σ).comp
      (measurable_const.sub (continuous_gaussianOffPinAction a' i).measurable)
  have hInt (y : RowOffPin i → ℂ) :
      D y * ENNReal.ofReal (‖(gaussianRowAction b (solvedGaussianRow a' i u y) + c*n)/a i‖ ^ 2) =
        k * (D y * H (solvedGaussianRow a' i u y)) := by
    rw [norm_div, div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    unfold H k
    ac_rfl
  change (∫⁻ y, D y * _ ∂ν) = _
  simp_rw [hInt]
  have hMeas : Measurable (fun y ↦ D y * H (solvedGaussianRow a' i u y)) :=
    hD.mul (hH.comp hs)
  rw [lintegral_const_mul _ hMeas]
  change k * pinnedGaussianRowDensity σ a' i H u = _
  rw [pinnedGaussianRowDensity_eq hσ a' i (div_self hi) hH u]
  unfold regressedGaussianRowDensity
  rw [← mul_assoc, circularGaussianDensity_normalized_row hσ a ⟨i,hi⟩ hi u, hu]
  simp_rw [show ∀ x, gaussianRowAtAction a' u x = gaussianRowAtAction a (-(c*m)) x by
    intro x
    rw [gaussianRowAtAction_coeff_div a x u hi, hu]]
  rfl


set_option maxHeartbeats 1100000 in
/-- Expected simple-root count on an open disk of an affine Gaussian
holomorphic function. The integral uses the original Gaussian action. -/
theorem lintegral_gaussianAffineRegularRootCount {σ : ℝ≥0} (hσ : 0 < σ)
    (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun z ↦ a z j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (c u : ℂ) (r : ℝ) (i : J) :
    (∫⁻ x, gaussianAffineRegularRootCount a m c u r i x
        ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
      ∫⁻ z in ball u r ∩ {z | a z i ≠ 0},
        gaussianAffineRootWeight σ (a z) (fun j ↦ deriv (fun w ↦ a w j) z)
          (m z) (deriv m z) c := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let ν := Measure.pi (fun _ : RowOffPin i ↦ circularGaussian σ)
  let N := gaussianAffineRegularRootCount a m c u r i
  let aD (z : ℂ) (j : J) := deriv (fun w ↦ a w j) z
  let B (y : RowOffPin i → ℂ) (z : ℂ) := gaussianOffPinAction (a z) i y + c*m z
  let BD (y : RowOffPin i → ℂ) (z : ℂ) := gaussianOffPinAction (aD z) i y + c*deriv m z
  let T (y : RowOffPin i → ℂ) (z : ℂ) := -B y z/a z i
  let V := ball u r ∩ {z | a z i ≠ 0}
  let G (y : RowOffPin i → ℂ) (z : ℂ) :=
    ENNReal.ofReal (‖(T y z * aD z i + BD y z)/a z i‖ ^ 2) *
      circularGaussianDensity σ (T y z)
  have hN : Measurable N := measurable_gaussianAffineRegularRootCount a m ha hm c u r i
  have hInsert : Measurable (insertPinnedRow (J := J) i) := (continuous_insertPinnedRow i).measurable
  have hNa : Measurable (fun q : (RowOffPin i → ℂ) × ℂ ↦ N (insertPinnedRow i q)) :=
    hN.comp hInsert
  have hArea (y : RowOffPin i → ℂ) :
      (∫⁻ d, N (insertPinnedRow i (y,d)) ∂circularGaussian σ) = ∫⁻ z in V, G y z := by
    have hBA : AnalyticOnNhd ℂ (B y) univ := by
      intro z hz
      unfold B gaussianOffPinAction
      apply AnalyticAt.add _ (analyticAt_const.mul (hm z hz))
      exact Finset.analyticAt_fun_sum _ fun j _ ↦ (ha j.val z hz).mul analyticAt_const
    have hDer (z : ℂ) : deriv (B y) z = BD y z := by
      have h : HasDerivAt (B y) (BD y z) z := by
        unfold B BD gaussianOffPinAction aD
        apply HasDerivAt.add _ ((hm z (mem_univ _)).differentiableAt.hasDerivAt.const_mul c)
        exact HasDerivAt.fun_sum (fun j _ ↦
          (ha j.val z (mem_univ _)).differentiableAt.hasDerivAt.mul_const (y j))
      exact h.deriv
    have hEq (d : ℂ) : N (insertPinnedRow i (y,d)) =
        (↑({z : ℂ | z ∈ ball u r ∧ a z i ≠ 0 ∧ d*a z i + B y z = 0 ∧
          d*aD z i + BD y z ≠ 0} : Set ℂ).encard : ℝ≥0∞) := by
      apply congrArg (fun S : Set ℂ ↦ (↑S.encard : ℝ≥0∞))
      ext z
      simp only [mem_ofPred_eq, aD, B, BD, gaussianRowAction_insertPinnedRow_raw]
      have hVal : gaussianOffPinAction (a z) i y + a z i*d + c*m z =
          d*a z i + (gaussianOffPinAction (a z) i y + c*m z) := by ring
      have hD : gaussianOffPinAction (fun j ↦ deriv (fun w ↦ a w j) z) i y +
            deriv (fun w ↦ a w i) z*d + c*deriv m z =
          d*deriv (fun w ↦ a w i) z +
            (gaussianOffPinAction (fun j ↦ deriv (fun w ↦ a w j) z) i y + c*deriv m z) := by ring
      rw [hVal,hD]
    have hMi : Measurable (fun d ↦ N (insertPinnedRow i (y,d))) :=
      hNa.comp (measurable_const.prodMk measurable_id)
    rw [circularGaussian_eq_withDensity hσ.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hMi]
    have hScalar := (affine_holomorphic_root_area (ha i) hBA
      (U := ball u r) measurableSet_ball).2 (circularGaussianDensity σ)
      (measurable_circularGaussianDensity σ)
    simp only [hDer] at hScalar
    let K (d : ℂ) := (↑({z : ℂ | z ∈ ball u r ∧ a z i ≠ 0 ∧ d*a z i + B y z = 0 ∧
        d*aD z i + BD y z ≠ 0} : Set ℂ).encard : ℝ≥0∞)
    change (∫⁻ d, K d * circularGaussianDensity σ d) = ∫⁻ z in V, G y z at hScalar
    change (∫⁻ d, circularGaussianDensity σ d * N (insertPinnedRow i (y,d))) =
      ∫⁻ z in V, G y z
    exact (lintegral_congr fun d ↦ (mul_comm _ _).trans
      (congrArg (fun k ↦ k * circularGaussianDensity σ d) (hEq d))).trans hScalar
  have hA₀ : Continuous a := continuous_pi fun j ↦ continuousOn_univ.mp (ha j).continuousOn
  have hA₁ : Continuous aD := continuous_pi fun j ↦ continuous_deriv_of_entire (ha j)
  have hm₀ : Continuous m := continuousOn_univ.mp hm.continuousOn
  have hm₁ : Continuous (deriv m) := continuous_deriv_of_entire hm
  have hB : Continuous (fun p : (RowOffPin i → ℂ) × ℂ ↦ B p.1 p.2) := by
    unfold B gaussianOffPinAction
    exact (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j.val).comp (hA₀.comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_fst)).add
      (continuous_const.mul (hm₀.comp continuous_snd))
  have hBD : Continuous (fun p : (RowOffPin i → ℂ) × ℂ ↦ BD p.1 p.2) := by
    unfold BD gaussianOffPinAction
    exact (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j.val).comp (hA₁.comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_fst)).add
      (continuous_const.mul (hm₁.comp continuous_snd))
  have hC₀ : Continuous (fun p : (RowOffPin i → ℂ) × ℂ ↦ a p.2 i) :=
    (continuous_apply i).comp (hA₀.comp continuous_snd)
  have hC₁ : Continuous (fun p : (RowOffPin i → ℂ) × ℂ ↦ aD p.2 i) :=
    (continuous_apply i).comp (hA₁.comp continuous_snd)
  have hT : Measurable (fun p : (RowOffPin i → ℂ) × ℂ ↦ T p.1 p.2) :=
    hB.measurable.neg.div hC₀.measurable
  have hG : Measurable (fun p : (RowOffPin i → ℂ) × ℂ ↦ G p.1 p.2) :=
    (((((hT.mul hC₁.measurable).add hBD.measurable).div hC₀.measurable).norm.pow_const 2).ennreal_ofReal).mul
      ((measurable_circularGaussianDensity σ).comp hT)
  change (∫⁻ x, N x ∂μ) = _
  have hMap : (ν.prod (circularGaussian σ)).map (insertPinnedRow i) = μ :=
    map_prod_insertPinnedRow σ i
  rw [← hMap, lintegral_map hN hInsert, lintegral_prod _ hNa.aemeasurable]
  simp_rw [hArea]
  change (∫⁻ y, ∫⁻ z in V, G y z ∂volume ∂ν) = _
  rw [lintegral_lintegral_swap (f := G) hG.aemeasurable]
  have hV : MeasurableSet V := measurableSet_ball.inter
    (measurableSet_eq_fun ((continuous_apply i).comp hA₀).measurable measurable_const).compl
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hV] with z hz
  have hi : a z i ≠ 0 := hz.2
  let a' (j : J) := a z j/a z i
  let h := -(c*m z)/a z i
  have hTz (y : RowOffPin i → ℂ) : T y z = h - gaussianOffPinAction a' i y := by
    unfold T B h gaussianOffPinAction a'
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    ring
  have hIntegrand (y : RowOffPin i → ℂ) : G y z =
      circularGaussianDensity σ (h - gaussianOffPinAction a' i y) *
        ENNReal.ofReal (‖(gaussianRowAction (aD z) (solvedGaussianRow a' i h y) +
          c*deriv m z)/a z i‖ ^ 2) := by
    unfold G solvedGaussianRow
    rw [gaussianRowAction_insertPinnedRow_raw, ← hTz]
    have he : T y z*aD z i + BD y z =
        gaussianOffPinAction (aD z) i y + aD z i*T y z + c*deriv m z := by
      unfold BD
      ring
    rw [he,mul_comm]
  change (∫⁻ y, G y z ∂ν) = _
  simp_rw [hIntegrand]
  exact lintegral_solved_affineRootWeight hσ (a z) (aD z) (m z) (deriv m z) c i hi


theorem half_physical_gaussianAffineRegularRootCount_le {σ : ℝ≥0} (hσ : 0 < σ)
    (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (ha : ∀ j, AnalyticOnNhd ℂ (fun z ↦ a z j) univ) (hm : AnalyticOnNhd ℂ m univ)
    (c u : ℂ) (r : ℝ) (i : J) (hc₀ : 1/2 ≤ ‖c‖ ^ 2) (hc₁ : ‖c‖ ^ 2 ≤ 1) :
    (1/2 : ℝ≥0∞) *
      (∫⁻ x, gaussianAffineRegularRootCount a m 1 u r i x
        ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤
      ∫⁻ x, gaussianAffineRegularRootCount a m c u r i x
        ∂Measure.pi (fun _ : J ↦ circularGaussian σ) := by
  rw [lintegral_gaussianAffineRegularRootCount hσ a m ha hm 1,
    lintegral_gaussianAffineRegularRootCount hσ a m ha hm c,
    ← lintegral_const_mul' _ _ (by simp)]
  have hV : MeasurableSet (ball u r ∩ {z | a z i ≠ 0}) :=
    measurableSet_ball.inter
      (measurableSet_eq_fun (continuousOn_univ.mp (ha i).continuousOn).measurable measurable_const).compl
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hV] with z hz
  exact half_physical_gaussianAffineRootWeight_le hσ _ _ ⟨i,hz.2⟩ _ _ c hc₀ hc₁

end NHBandPoisson
